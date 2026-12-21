#!/bin/sh
# Entry point of Sprint 15. Every command runs in Podman without network access.
#
#   sh container/sprint15.sh random    H14: the finder and `to_dual` with the random links, once
#   sh container/sprint15.sh bound     H14: the bound of 21 December 2026, if the random run does not end
#   sh container/sprint15.sh gate      H15: planted files and development links, in a copy of their own
#   sh container/sprint15.sh first     H15: clean links and their theorems in Mathlib's source, once
#   sh container/sprint15.sh second    H15: doubtful links on top of what survived, once
#   sh container/sprint15.sh wide      H16: the rest of the clean links, in the whole of Mathlib, once
#   sh container/sprint15.sh missing   statements Mathlib lacks, compared with all of Mathlib
#   sh container/sprint15.sh tables    write docs/generated/sprint15-*.md from the records
#   sh container/sprint15.sh patch     write the last state of H16 as docs/generated/sprint15-wide.patch
#
# Needs the recorded results of Sprints 12 to 14 in corpora/cache/sprint7.
# The pinned Mathlib is never changed. Copies are Podman volumes named consilean-mathlib-v4.37.1-<name>.
set -eu

root=$(cd "$(dirname "$0")/.." && pwd -P)
cache=$root/corpora/cache/sprint7
image=localhost/consilean-sprint7:v4.37.1
pinned=consilean-mathlib-v4.37.1

# run <cpus> <memory> <generated: ro|rw> <copy or empty> <command>. With a copy, that is the library that can be changed.
run() {
    cpus=$1 memory=$2 generated=$3 copy=$4
    shift 4
    library=$pinned:/mathlib:ro
    [ -z "$copy" ] || library=$pinned-$copy:/mathlib:rw
    podman run --rm --network=none --read-only --read-only-tmpfs=false \
        --tmpfs=/tmp:rw,size=1g,mode=1777 --cap-drop=ALL --security-opt=no-new-privileges \
        --userns=keep-id --pids-limit=2048 --cpus="$cpus" --memory="$memory" --memory-swap="$memory" \
        --volume="$root:/src:ro" --volume="$root/docs/generated:/src/docs/generated:$generated" \
        --volume="$cache:/cache:rw" --volume="$library" --volume="$pinned:/pinned:ro" \
        --env=CONSILEAN_THREADS="$cpus" --env=PYTHONDONTWRITEBYTECODE=1 --env=PYTHONPATH=/src --env=HOME=/tmp \
        --env=CONSILEAN_SPRINT7_MATHLIB=/mathlib --env=CONSILEAN_SPRINT15_PINNED=/pinned --env=CONSILEAN_SPRINT7_CACHE=/cache \
        "$image" "$@"
}

# fresh <name> [from]: a new copy of the pinned library, or of another copy. Blocks on disk are shared until they change.
fresh() {
    podman volume rm --force "$pinned-$1" > /dev/null
    podman volume create "$pinned-$1" > /dev/null
    podman run --rm --network=none --user root --volume="$pinned${2:+-$2}:/from:ro" --volume="$pinned-$1:/to:rw" \
        "$image" cp -a --reflink=auto /from/. /to/
}

main="python -m consilean.anonhash.sprint15"
case "${1:-}" in
    random) run 5 19g ro "" $main random ;;
    bound) run 2 8g ro "" $main bound ;;
    gate) fresh gate; run 6 12g ro gate $main gate ;;
    first) fresh first; run 9 28g ro first $main first ;;
    second) fresh second first; run 9 28g ro second $main second ;;
    wide) fresh wide first; run 10 28g ro wide $main wide ;;
    missing) run 2 10g ro "" $main missing ;;
    tables) run 2 6g rw "" $main tables ;;
    patch) run 1 2g rw wide $main patch ;;
    *) echo "usage: sh container/sprint15.sh random|bound|gate|first|second|wide|missing|tables|patch" >&2; exit 2 ;;
esac
