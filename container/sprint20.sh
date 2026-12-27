#!/bin/sh
# Entry point of Sprint 20. Every command runs in Podman without network access, on Mathlib v4.34.0.
#
#   sh container/sprint20.sh control   H21, gate 1: the new program finds the known hits
#   sh container/sprint20.sh draw      both arms; stops cleanly after CONSILEAN_SECONDS and goes on when it is called again
#   sh container/sprint20.sh more      further draws for the total, apart from H21
#   sh container/sprint20.sh kernel    every seed that is left again, with the coarse table and with the kernel
#   sh container/sprint20.sh verify    every claimed proof again, written down and seen by the kernel
#   sh container/sprint20.sh further   the further draws, to docs/generated/sprint20-more.json
#   sh container/sprint20.sh count     the result, to docs/generated/sprint20.md
#
# Needs the files that `container/sprint18.sh` writes with hits, others and facts, and what that script needs.
set -eu

root=$(cd "$(dirname "$0")/.." && pwd -P)
before=$root/corpora/cache/sprint18
work=$root/corpora/cache/sprint20
threads=${CONSILEAN_THREADS:-8}
mkdir -p "$work/ol" "$work/drawn" "$work/more" "$work/control"

run() {
    podman run --rm --network=none --read-only --read-only-tmpfs=false \
        --tmpfs=/tmp:rw,size=2g,mode=1777 --cap-drop=ALL --security-opt=no-new-privileges \
        --userns=keep-id --pids-limit=512 --cpus="$threads" --memory=20g --memory-swap=20g \
        --volume="$root:/src:ro" --volume="$root/docs/generated:/src/docs/generated:rw" --volume="$work:/work:rw" \
        --volume="$before/hits:/hits:ro" --volume=consilean-mathlib-v4.34.0:/mathlib/.lake/packages:ro \
        --env=PYTHONDONTWRITEBYTECODE=1 --env=PYTHONPATH=/src --env=HOME=/tmp --env=CONSILEAN_THREADS="$threads" \
        --env=CONSILEAN_SECONDS="${CONSILEAN_SECONDS:-86400}" --env=CONSILEAN_SPRINT16_WORK=/work --env=CONSILEAN_LOG=/work/log \
        --env=CONSILEAN_NAMES=/work/theorems.names --env=CONSILEAN_LATER=/work/later.txt --env=CONSILEAN_USES=/work/uses.tsv \
        localhost/consilean-sprint11:v4.34.0 sh -c "$setup$1"
}

# The rules are compiled to native code, since the interpreter is slow on them.
setup='
set -eu
path=/work/ol
for lib in /mathlib/.lake/packages/*/.lake/build/lib/lean; do path=$path:$lib; done
export LEAN_PATH=$path
step() { python -m consilean.anonhash.sprint20 "$1"; }
driver() { (cd /src/lean && lean --load-dynlib=/work/ol/libSeeds.so "$1.lean"); }
build() {
    cd /src/lean
    for m in AnonymousHash Holes Seeds Steer; do
        lean -o "/work/ol/$m.olean" -c "/tmp/$m.c" "$m.lean"
        leanc -c -fPIC -O3 -DLEAN_EXPORTING -o "/tmp/$m.o" "/tmp/$m.c"
    done
    leanc -shared -o /work/ol/libSeeds.so /tmp/AnonymousHash.o /tmp/Holes.o /tmp/Seeds.o /tmp/Steer.o
}
'

case "${1:-}" in
    control)
        cp "$before/theorems.names" "$before/later.txt" "$before/proofs.tsv" "$before/proving.tsv" "$before/tried.tsv" "$before/hits/hits.tsv" "$work/"
        run 'build; step uses
            CONSILEAN_SEEDS=/hits CONSILEAN_OUT=/work/control driver SeedsControl
            step control' ;;
    draw)
        run 'CONSILEAN_OUT=/work/drawn CONSILEAN_SHARDS="1000 500" CONSILEAN_DRAWS=2000 driver SeedsSteer' ;;
    more)
        run 'CONSILEAN_OUT=/work/more CONSILEAN_SHARDS="1500 300" CONSILEAN_DRAWS=2000 driver SeedsSteer' ;;
    kernel)
        run 'step seeds
            CONSILEAN_PAIRS=/work/hits.pairs CONSILEAN_SEEDS=/work/drawn CONSILEAN_OUT=/work/strict.tsv driver SeedsStrict
            CONSILEAN_NAMES=/work/hits.names CONSILEAN_SEEDS=/work/drawn CONSILEAN_OUT=/work/kernel.tsv driver SeedsCheck' ;;
    verify)
        mkdir -p "$work/verify/ol"
        run 'step claims
            export LEAN_PATH=$LEAN_PATH:/work/verify/ol
            (cd /src/lean && lean -o /work/verify/ol/Sound.olean Sound.lean)
            for part in drawn more; do
                if [ -s "/work/verify/$part.tsv" ]; then continue; fi
                CONSILEAN_PAIRS=/work/verify/$part.pairs CONSILEAN_SEEDS=/work/$part CONSILEAN_OUT=/work/verify/$part.tsv driver SeedsVerify
            done' ;;
    further)
        run 'step further-hits
            CONSILEAN_NAMES=/work/verify/more.hits CONSILEAN_SEEDS=/work/more CONSILEAN_OUT=/work/verify/more.kernel driver SeedsCheck
            step further' ;;
    count) run "step count" ;;
    *) echo "usage: sh container/sprint20.sh control|draw|more|kernel|verify|further|count" >&2; exit 2 ;;
esac
