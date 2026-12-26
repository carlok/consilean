#!/bin/sh
# Entry point of Sprint 19. Every command runs in Podman without network access, on Mathlib v4.34.0.
#
#   sh container/sprint19.sh kernel    H20, both gates: every hit and every random seed of Sprint 18, in a second process
#   sh container/sprint19.sh others    draw the others again without the refused ones, and measure those that are new
#   sh container/sprint19.sh settle    fit the weights on the development half
#   sh container/sprint19.sh final     score the test half, once
#   sh container/sprint19.sh tables    write docs/generated/sprint19.md
#
# Needs the files that `container/sprint18.sh` writes with hits, others, kernel and facts, and what that script needs.
set -eu

root=$(cd "$(dirname "$0")/.." && pwd -P)
cache=$root/corpora/cache
before=$cache/sprint18
work=$cache/sprint19
mkdir -p "$work/hits" "$work/seeds" "$work/all" "$work/ol"

run() {
    podman run --rm --network=none --read-only --read-only-tmpfs=false \
        --tmpfs=/tmp:rw,size=2g,mode=1777 --cap-drop=ALL --security-opt=no-new-privileges \
        --userns=keep-id --pids-limit=512 --cpus=7 --memory=18g --memory-swap=18g \
        --volume="$root:/src:ro" --volume="$root/docs/generated:/src/docs/generated:rw" --volume="$work:/work:rw" \
        --volume="$cache/sprint7:/cache:ro" --volume="$cache/sprint11:/older:ro" \
        --volume=consilean-mathlib-v4.34.0:/mathlib/.lake/packages:ro \
        --env=PYTHONDONTWRITEBYTECODE=1 --env=PYTHONPATH=/src --env=HOME=/tmp --env=CONSILEAN_THREADS=7 \
        --env=CONSILEAN_SPRINT16_WORK=/work --env=CONSILEAN_SPRINT7_CACHE=/cache --env=CONSILEAN_SPRINT11_OLDER=/older \
        localhost/consilean-sprint11:v4.34.0 sh -c "$setup$1"
}

setup='
set -eu
path=/work/ol
for lib in /mathlib/.lake/packages/*/.lake/build/lib/lean; do path=$path:$lib; done
export LEAN_PATH=$path
step() { python -m consilean.anonhash.sprint19 "$1"; }
driver() { (cd /src/lean && lean --load-dynlib=/work/ol/libSeeds.so "$1.lean"); }
'

case "${1:-}" in
    kernel)
        cp "$before"/hits/hits.* "$work/hits/"
        cp "$before"/seeds/*.tsv "$work/seeds/"
        cp "$before"/seeds/*.olean "$before/hits/hits.olean" "$work/all/"
        cp "$before"/ol/* "$work/ol/"
        cp "$before/theorems.names" "$before/proofs.tsv" "$before/statements.tsv" "$before/proving.tsv" "$work/"
        cp "$before/effort.tsv" "$work/effort18.tsv"
        run 'step names
            CONSILEAN_NAMES=/work/all.names CONSILEAN_SEEDS=/work/all CONSILEAN_OUT=/work/kernel.tsv driver SeedsCheck
            step gates' ;;
    others)
        run 'step sample
            CONSILEAN_NAMES=/work/missing.names CONSILEAN_SEEDS=/work/all CONSILEAN_LIMIT=10000 CONSILEAN_OUT=/work/effort19.tsv driver SeedsEffort
            step merge' ;;
    settle | final | tables) run "step $1" ;;
    *) echo "usage: sh container/sprint19.sh kernel|others|settle|final|tables" >&2; exit 2 ;;
esac
