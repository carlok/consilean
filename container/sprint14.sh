#!/bin/sh
# Entry point of Sprint 14. Every command runs in Podman without network access.
#
#   sh container/sprint14.sh gates     planted cases and development links, before either test
#   sh container/sprint14.sh search    the finder with the clean links only
#   sh container/sprint14.sh score     both tests and the controls, once
#   sh container/sprint14.sh explore   exploratory: who wrote the pairs
#   sh container/sprint14.sh tables    write the tables again from recorded results
#
# Needs the recorded results of Sprints 12 and 13 in corpora/cache/sprint7.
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

main="python -m consilean.anonhash.sprint14"
case "${1:-}" in
    gates) run 4 15g ro $main gates; run 1 4g rw $main tables ;;
    search) run 5 15g ro $main search ;;
    score) run 4 15g ro $main score; run 1 4g rw $main tables ;;
    explore) run 2 8g rw python -m consilean.anonhash.explore14 ;;
    tables) run 1 4g rw $main tables ;;
    *) echo "usage: sh container/sprint14.sh gates|search|score|explore|tables" >&2; exit 2 ;;
esac
