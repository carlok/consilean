#!/bin/sh
# Entry point of Sprint 22. Every command runs in Podman without network access, on Mathlib v4.37.1.
#
#   sh container/sprint22.sh build      compile the programs. Needs the lists of Sprint 21: sh container/sprint21.sh build
#   sh container/sprint22.sh described  the theorems of Mathlib that are mixed into the lists for reading
#   sh container/sprint22.sh control    gate 1: known pairs through the program that makes the seeds
#   sh container/sprint22.sh make N     level N: every pair that meets at a rare notion
#   sh container/sprint22.sh sift N     level N: slow checks from the top of the lists down, kernel, and 120 statements to read
#   sh container/sprint22.sh reveal N   level N: join the grades of both readers with the origins
#
# A command that was stopped goes on where it was when it is given again.
# For a check on a few seeds: CONSILEAN_SPRINT22_WORK is another folder, and CONSILEAN_TARGET the number of seeds of each list.
set -eu

root=$(cd "$(dirname "$0")/.." && pwd -P)
work=${CONSILEAN_SPRINT22_WORK:-$root/corpora/cache/sprint22}
before=$root/corpora/cache/sprint21
threads=${CONSILEAN_THREADS:-9}
level=${2:-1}
mkdir -p "$work/ol" "$work/level$level/made" "$work/level$level/picked"

run() {
    podman run --rm --network=none --read-only --read-only-tmpfs=false \
        --tmpfs=/tmp:rw,size=2g,mode=1777 --cap-drop=ALL --security-opt=no-new-privileges \
        --userns=keep-id --pids-limit=512 --cpus="$threads" --memory=20g --memory-swap=20g \
        --volume="$root:/src:ro" --volume="$root/docs/generated:/src/docs/generated:rw" --volume="$work:/work:rw" \
        --volume="$before:/before:ro" --volume=consilean-mathlib-v4.37.1:/mathlib:ro \
        --env=PYTHONDONTWRITEBYTECODE=1 --env=PYTHONPATH=/src --env=HOME=/tmp --env=CONSILEAN_THREADS="$threads" \
        --env=CONSILEAN_SECONDS="${CONSILEAN_SECONDS:-43200}" --env=LEVEL="$level" --env=CONSILEAN_LEVEL="$level" --env=CONSILEAN_FROM="${level}0000" \
        --env=CONSILEAN_MOST=2000000 --env=CONSILEAN_TARGET="${CONSILEAN_TARGET:-}" --env=CONSILEAN_SPRINT16_WORK=/work --env=CONSILEAN_LOG=/work/log --env=CONSILEAN_LIMIT=10000 \
        --env=CONSILEAN_NAMES=/before/theorems.names \
        localhost/consilean-sprint7:v4.37.1 sh -c "$setup$1"
}

# The rules are compiled to native code, since the interpreter is slow on them.
setup='
set -eu
path=/work/ol
for lib in /mathlib/.lake/build/lib/lean /mathlib/.lake/packages/*/.lake/build/lib/lean; do path=$path:$lib; done
export LEAN_PATH=$path
here=/work/level$LEVEL
step() { python -m consilean.anonhash.sprint22 "$@"; }
driver() { (cd /src/lean && lean --load-dynlib=/work/ol/libSeeds.so "$1.lean"); }
build() {
    cd /src/lean
    objects=
    for m in AnonymousHash Holes Seeds Steer Sound Search Joint; do
        lean -o "/work/ol/$m.olean" -c "/tmp/$m.c" "$m.lean"
        leanc -c -fPIC -O3 -DLEAN_EXPORTING -o "/tmp/$m.o" "/tmp/$m.c"
        objects="$objects /tmp/$m.o"
    done
    leanc -shared -o /work/ol/libSeeds.so $objects
}
# The slow checks for one list. Each notion has a share, and if that is too small for enough seeds it grows.
sift() {
    for cap in $3; do
        while true; do
            CONSILEAN_CHOSEN=$here/line.$1 CONSILEAN_ENOUGH=$2 CONSILEAN_CAP=$cap CONSILEAN_SEEDS=$here/made CONSILEAN_OUT=$here/sifted driver JointSift
            code=0; step pick "$LEVEL" "$1" || code=$?
            case $code in 0) return ;; 1) break ;; 3) ;; *) exit "$code" ;; esac
        done
    done
}
# The lists share the limit for each notion when they are read, so a few seeds more may be needed than each list by itself has.
rest() {
    while true; do
        code=0; step rest "$LEVEL" || code=$?
        case $code in 0) return ;; 3) ;; *) exit "$code" ;; esac
        CONSILEAN_CHOSEN=$here/line.rest CONSILEAN_ENOUGH=20 CONSILEAN_CAP=2 CONSILEAN_SEEDS=$here/made CONSILEAN_OUT=$here/sifted driver JointSift
    done
}
'

case "${1:-}" in
    build) run 'build' ;;
    described) run 'CONSILEAN_OUT=/work/described.tsv driver JointDocs' ;;
    control)
        mkdir -p "$work/control/made"
        run '[ -s /work/control/pilots.tsv ] || CONSILEAN_PILOTS=/before/again/drawn:/before/pilot2/drawn CONSILEAN_OUT=/work/control/pilots.tsv driver JointPilots
            step wanted
            CONSILEAN_ONLY=/work/control/only CONSILEAN_LEVEL=1 CONSILEAN_FROM=90000 CONSILEAN_OUT=/work/control/made driver JointMake
            step control' ;;
    make)
        run 'if [ "$LEVEL" -gt 1 ]; then
                below=/work/level$((LEVEL - 1))
                export CONSILEAN_KEPT=$below/picked CONSILEAN_KEPT_ROWS=$below/kept.tsv
            fi
            CONSILEAN_OUT=$here/made driver JointMake
            step count "$LEVEL"' ;;
    sift)
        run 'if [ "$LEVEL" -gt 1 ]; then export CONSILEAN_KEPT=/work/level$((LEVEL - 1))/picked; fi
            enough=$(step enough "$LEVEL")
            while true; do
                step order "$LEVEL"
                sift random "$enough" "2 4 8 16 1000"
                sift short "$enough" "2 4 8 16 1000"
                sift all 40 1000000
                rest
                step gather "$LEVEL"
                CONSILEAN_CHOSEN=$here/picked.names CONSILEAN_SEEDS=$here/made CONSILEAN_OUT=$here/picked/picked.olean driver JointGather
                CONSILEAN_NAMES=$here/picked.names CONSILEAN_SEEDS=$here/picked CONSILEAN_OUT=$here/kernel.tsv driver SeedsCheck
                code=0; step settle "$LEVEL" || code=$?
                case $code in 0) break ;; 3) ;; *) exit "$code" ;; esac
            done
            CONSILEAN_CHOSEN=$here/reading.names CONSILEAN_SEEDS=$here/picked CONSILEAN_OUT=$here/reading.printed driver JointPrint' ;;
    reveal) run 'step reveal "$LEVEL"' ;;
    *) echo "usage: sh container/sprint22.sh build|described|control|make N|sift N|reveal N" >&2; exit 2 ;;
esac
