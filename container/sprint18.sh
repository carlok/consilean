#!/bin/sh
# Entry point of Sprint 18. Every command runs in Podman without network access, on Mathlib v4.34.0.
#
#   sh container/sprint18.sh hits      H19, gate 1: seeds from the parents that later proofs name
#   sh container/sprint18.sh listing   write the hits of the development half to docs/generated/sprint18-hits.md
#   sh container/sprint18.sh others    random seeds, mixed with the hits under neutral names
#   sh container/sprint18.sh kernel    H19, gate 2: every scored seed again, in a second process
#   sh container/sprint18.sh facts     what the scores read: proofs, statements, effort of automation
#   sh container/sprint18.sh settle    fit the weights on the development half
#   sh container/sprint18.sh final     score the test half, once
#   sh container/sprint18.sh tables    write docs/generated/sprint18.md
#
# Needs the recorded tables of Sprints 7 and 11, the files that `container/sprint16.sh later` writes, the image of
# Sprint 11 and the volume consilean-mathlib-v4.34.0, a copy of the packages of that library.
set -eu

root=$(cd "$(dirname "$0")/.." && pwd -P)
cache=$root/corpora/cache
work=$cache/sprint18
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

# The rules are compiled to native code, since the interpreter is slow on them.
setup='
set -eu
path=/work/ol
for lib in /mathlib/.lake/packages/*/.lake/build/lib/lean; do path=$path:$lib; done
export LEAN_PATH=$path
step() { python -m consilean.anonhash.sprint18 "$1"; }
driver() { (cd /src/lean && lean --load-dynlib=/work/ol/libSeeds.so "$1.lean"); }
build() {
    cd /src/lean
    lean -o /work/ol/AnonymousHash.olean AnonymousHash.lean
    lean -o /work/ol/Holes.olean Holes.lean
    lean -o /work/ol/Seeds.olean -c /tmp/Seeds.c Seeds.lean
    leanc -c -fPIC -O3 -DLEAN_EXPORTING -o /tmp/Seeds.o /tmp/Seeds.c
    leanc -shared -o /work/ol/libSeeds.so /tmp/Seeds.o
}
'

case "${1:-}" in
    hits)
        cp "$cache/sprint16/later.txt" "$cache/sprint16/theorems.names" "$work/"
        run 'build; step tried
            CONSILEAN_NAMES=/work/theorems.names CONSILEAN_LATER=/work/later.txt CONSILEAN_TRIED=/work/tried.tsv CONSILEAN_OUT=/work/hits/hits driver SeedsKnown
            step gate' ;;
    others)
        run 'CONSILEAN_NAMES=/work/theorems.names CONSILEAN_OUT=/work/seeds CONSILEAN_SHARDS="0 70" CONSILEAN_DRAWS="400 150" CONSILEAN_SECONDS=5400 driver SeedsMake
            CONSILEAN_NAMES=/work/theorems.names CONSILEAN_OUT=/work/seeds CONSILEAN_SHARDS="70 30" CONSILEAN_DRAWS="400" CONSILEAN_SECONDS=5400 driver SeedsMake
            CONSILEAN_LATER=/work/later.txt CONSILEAN_SEEDS=/work/seeds CONSILEAN_OUT=/work/proving.tsv driver SeedsHits
            step sample
            cp /work/seeds/*.olean /work/hits/hits.olean /work/all/' ;;
    kernel)
        run 'CONSILEAN_NAMES=/work/scored.names CONSILEAN_SEEDS=/work/all CONSILEAN_OUT=/work/kernel.tsv driver SeedsCheck
            step kernel' ;;
    facts)
        run 'CONSILEAN_NAMES=/work/theorems.names CONSILEAN_OUT=/work/proofs.tsv driver SeedsProofs
            CONSILEAN_NAMES=/work/theorems.names CONSILEAN_OUT=/work/statements.tsv driver SeedsStatements
            CONSILEAN_NAMES=/work/scored.names CONSILEAN_SEEDS=/work/all CONSILEAN_LIMIT=10000 CONSILEAN_OUT=/work/effort.tsv driver SeedsEffort' ;;
    listing | settle | final | tables) run "step $1" ;;
    *) echo "usage: sh container/sprint18.sh hits|listing|others|kernel|facts|settle|final|tables" >&2; exit 2 ;;
esac
