#!/bin/sh
# Entry point of Sprint 16. Every command runs in Podman without network access.
#
#   sh container/sprint16.sh reach    H17, gate 1: how many later theorems three combinations could reach
#   sh container/sprint16.sh later    the later statements, written for the older Lean
#
# Needs the recorded tables of Sprints 7 and 11 in corpora/cache.
set -eu

root=$(cd "$(dirname "$0")/.." && pwd -P)
work=$root/corpora/cache/sprint16
mkdir -p "$work"

run() {
    cpus=$1 memory=$2
    shift 2
    podman run --rm --network=none --read-only --read-only-tmpfs=false \
        --tmpfs=/tmp:rw,size=1g,mode=1777 --cap-drop=ALL --security-opt=no-new-privileges \
        --userns=keep-id --pids-limit=512 --cpus="$cpus" --memory="$memory" --memory-swap="$memory" \
        --volume="$root:/src:ro" --volume="$root/docs/generated:/src/docs/generated:rw" \
        --volume="$root/corpora/cache/sprint7:/cache:rw" --volume="$root/corpora/cache/sprint11:/older:ro" \
        --volume=consilean-mathlib-v4.37.1:/mathlib:ro \
        --env=CONSILEAN_THREADS="$cpus" --env=PYTHONDONTWRITEBYTECODE=1 --env=PYTHONPATH=/src --env=HOME=/tmp \
        --env=CONSILEAN_SPRINT7_MATHLIB=/mathlib --env=CONSILEAN_SPRINT7_CACHE=/cache \
        --volume="$work:/work:rw" --env=CONSILEAN_SPRINT16_WORK=/work --env=CONSILEAN_SIDE=newer \
        --env=CONSILEAN_SPRINT11_OLDER=/older localhost/consilean-sprint7:v4.37.1 "$@"
}

case "${1:-}" in
    later) run 2 12g python -m consilean.anonhash.sprint16 later ;;
    reach) run 2 14g python -m consilean.anonhash.sprint16 reach ;;
    *) echo "usage: sh container/sprint16.sh reach|later" >&2; exit 2 ;;
esac
