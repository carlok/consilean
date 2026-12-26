#!/bin/sh
# Entry point of Sprint 21. Every command runs in Podman without network access, on Mathlib v4.37.1.
#
#   sh container/sprint21.sh build     compile the programs and list the theorems
#   sh container/sprint21.sh form      gate 1: the checks of form on 1,000 real theorems
#   sh container/sprint21.sh check     200 draws through every program, which count for nothing
#   sh container/sprint21.sh pilot     gate 2: 50,000 draws of level 1 and the slow checks on a random choice
#   sh container/sprint21.sh sixty     print 60 random seeds that passed everything
#
# CONSILEAN_PILOT is the number of the pilot, 1 or 2. Each has shards of its own.
# CONSILEAN_FIRST says how the first parent is drawn, `even` or `used`. Needs corpora/cache/sprint7/h7.tsv.
set -eu

root=$(cd "$(dirname "$0")/.." && pwd -P)
work=$root/corpora/cache/sprint21
threads=${CONSILEAN_THREADS:-8}
pilot=pilot${CONSILEAN_PILOT:-2}
mkdir -p "$work/ol" "$work/$pilot/drawn"

run() {
    podman run --rm --network=none --read-only --read-only-tmpfs=false \
        --tmpfs=/tmp:rw,size=2g,mode=1777 --cap-drop=ALL --security-opt=no-new-privileges \
        --userns=keep-id --pids-limit=512 --cpus="$threads" --memory=20g --memory-swap=20g \
        --volume="$root:/src:ro" --volume="$root/docs/generated:/src/docs/generated:rw" --volume="$work:/work:rw" \
        --volume="$root/corpora/cache/sprint7:/cache:ro" --volume=consilean-mathlib-v4.37.1:/mathlib:ro \
        --env=PYTHONDONTWRITEBYTECODE=1 --env=PYTHONPATH=/src --env=HOME=/tmp --env=CONSILEAN_THREADS="$threads" \
        --env=CONSILEAN_SECONDS="${CONSILEAN_SECONDS:-43200}" --env=CONSILEAN_FIRST="${CONSILEAN_FIRST:-even}" \
        --env=PILOT="$pilot" --env=FROM=$((1950 + 50 * ${CONSILEAN_PILOT:-2})) --env=CONSILEAN_SPRINT16_WORK=/work --env=CONSILEAN_SPRINT7_CACHE=/cache --env=CONSILEAN_LOG=/work/log --env=CONSILEAN_LIMIT=10000 \
        --env=CONSILEAN_NAMES=/work/theorems.names --env=CONSILEAN_USES=/work/uses.tsv \
        localhost/consilean-sprint7:v4.37.1 sh -c "$setup$1"
}

# The rules are compiled to native code, since the interpreter is slow on them.
setup='
set -eu
path=/work/ol
for lib in /mathlib/.lake/build/lib/lean /mathlib/.lake/packages/*/.lake/build/lib/lean; do path=$path:$lib; done
export LEAN_PATH=$path
step() { python -m consilean.anonhash.sprint21 "$1"; }
driver() { (cd /src/lean && lean --load-dynlib=/work/ol/libSeeds.so "$1.lean"); }
build() {
    cd /src/lean
    for m in AnonymousHash Holes Seeds Steer Sound Search; do
        lean -o "/work/ol/$m.olean" -c "/tmp/$m.c" "$m.lean"
        leanc -c -fPIC -O3 -DLEAN_EXPORTING -o "/tmp/$m.o" "/tmp/$m.c"
    done
    leanc -shared -o /work/ol/libSeeds.so /tmp/AnonymousHash.o /tmp/Holes.o /tmp/Seeds.o /tmp/Steer.o /tmp/Sound.o /tmp/Search.o
}
'

case "${1:-}" in
    build)
        run 'build
            [ -s /work/theorems.names ] || step names
            [ -s /work/uses.tsv ] && exit
            CONSILEAN_OUT=/work/proofs.tsv driver SeedsProofs
            step uses' ;;
    form)
        run 'CONSILEAN_MOST=1000 CONSILEAN_OUT=/work/form.tsv driver SearchForm
            step form' ;;
    check)
        mkdir -p "$work/check"
        run 'CONSILEAN_OUT=/work/check CONSILEAN_LEVEL=1 CONSILEAN_SHARDS="9000 2" CONSILEAN_DRAWS=100 driver SearchDraw
            cut -f1,7 /work/check/9000.tsv /work/check/9001.tsv | grep "ok$" | cut -f1 > /work/check.chosen
            CONSILEAN_CHOSEN=/work/check.chosen CONSILEAN_SEEDS=/work/check CONSILEAN_OUT=/work/check.sifted driver SearchSift
            CONSILEAN_CHOSEN=/work/check.chosen CONSILEAN_SEEDS=/work/check CONSILEAN_OUT=/work/check.printed driver SearchPrint' ;;
    pilot)
        run 'CONSILEAN_OUT=/work/$PILOT/drawn CONSILEAN_LEVEL=1 CONSILEAN_SHARDS="$FROM 50" CONSILEAN_DRAWS=1000 driver SearchDraw
            step choose
            CONSILEAN_CHOSEN=/work/$PILOT/chosen CONSILEAN_SEEDS=/work/$PILOT/drawn CONSILEAN_OUT=/work/$PILOT/sifted driver SearchSift
            step pilot' ;;
    sixty)
        run 'step sixty
            CONSILEAN_CHOSEN=/work/$PILOT/sixty CONSILEAN_SEEDS=/work/$PILOT/drawn CONSILEAN_OUT=/work/$PILOT/printed driver SearchPrint' ;;
    *) echo "usage: sh container/sprint21.sh build|form|check|pilot|sixty" >&2; exit 2 ;;
esac
