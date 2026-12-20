#!/bin/sh
# Entry point of Sprint 15. Every command runs in Podman without network access.
#
#   sh container/sprint15.sh random    H14: the finder and `to_dual` with the random links, once
#
# Needs the recorded results of Sprints 12 to 14 in corpora/cache/sprint7.
set -eu

root=$(cd "$(dirname "$0")/.." && pwd -P)
cache=$root/corpora/cache/sprint7

# run <cpus> <memory> <generated: ro|rw> <command>
run() {
    cpus=$1 memory=$2 generated=$3
    shift 3
    podman run --rm --network=none --read-only --read-only-tmpfs=false \
        --tmpfs=/tmp:rw,size=1g,mode=1777 --cap-drop=ALL --security-opt=no-new-privileges \
        --userns=keep-id --pids-limit=512 --cpus="$cpus" --memory="$memory" --memory-swap="$memory" \
        --volume="$root:/src:ro" --volume="$root/docs/generated:/src/docs/generated:$generated" \
        --volume="$cache:/cache:rw" \
        --volume=consilean-mathlib-v4.37.1:/mathlib:ro \
        --env=CONSILEAN_THREADS="$cpus" --env=PYTHONDONTWRITEBYTECODE=1 --env=PYTHONPATH=/src --env=HOME=/tmp \
        --env=CONSILEAN_SPRINT7_MATHLIB=/mathlib --env=CONSILEAN_SPRINT7_CACHE=/cache \
        localhost/consilean-sprint7:v4.37.1 "$@"
}

main="python -m consilean.anonhash.sprint15"
case "${1:-}" in
    random) run 5 15g ro $main random ;;
    *) echo "usage: sh container/sprint15.sh random" >&2; exit 2 ;;
esac
