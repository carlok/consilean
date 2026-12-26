#!/bin/sh
# Entry point of Sprint 17. Every command runs in Podman without network access, on Mathlib v4.34.0.
#
#   sh container/sprint17.sh changes    H18: the changes of the generator on the hidden theorems of Sprint 16
#
# Needs the image of Sprint 11 and the volume consilean-mathlib-v4.34.0, a copy of the packages of that library.
set -eu

root=$(cd "$(dirname "$0")/.." && pwd -P)
work=$root/corpora/cache/sprint17
mkdir -p "$work"

run() {
    podman run --rm --network=none --read-only --read-only-tmpfs=false \
        --tmpfs=/tmp:rw,size=1g,mode=1777 --cap-drop=ALL --security-opt=no-new-privileges \
        --userns=keep-id --pids-limit=512 --cpus=6 --memory=16g --memory-swap=16g \
        --volume="$root:/src:ro" --volume="$root/docs/generated:/src/docs/generated:rw" --volume="$work:/work:rw" \
        --volume=consilean-mathlib-v4.34.0:/mathlib/.lake/packages:ro \
        --env=PYTHONDONTWRITEBYTECODE=1 --env=PYTHONPATH=/src --env=HOME=/tmp \
        --env=CONSILEAN_SPRINT16_WORK=/work --env=CONSILEAN_THREADS=6 \
        --env=CONSILEAN_PLANTED=/work/s17.planted --env=CONSILEAN_NAMES=/work/s17.names --env=CONSILEAN_OUT=/work/s17.tsv \
        localhost/consilean-sprint11:v4.34.0 "$@"
}

# The rules are compiled to native code, since the interpreter is slow on them.
changes='
set -eu
path=/tmp
for lib in /mathlib/.lake/packages/*/.lake/build/lib/lean; do path=$path:$lib; done
export LEAN_PATH=$path
cd /src/lean
lean -o /tmp/Seeds.olean -c /tmp/Seeds.c Seeds.lean
leanc -c -fPIC -O3 -DLEAN_EXPORTING -o /tmp/Seeds.o /tmp/Seeds.c
leanc -shared -o /tmp/libSeeds.so /tmp/Seeds.o
python -m consilean.anonhash.sprint17 prepare
lean --load-dynlib=/tmp/libSeeds.so SeedsTry.lean
python -m consilean.anonhash.sprint17 table
'

case "${1:-}" in
    changes) run sh -c "$changes" ;;
    *) echo "usage: sh container/sprint17.sh changes" >&2; exit 2 ;;
esac
