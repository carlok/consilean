#!/bin/sh
# Entry point of Sprint 12. Every command runs in Podman without network access.
#
#   sh container/sprint12.sh extras       read from both libraries what the key files leave out
#   sh container/sprint12.sh planted      the planted theories
#   sh container/sprint12.sh trial [key]  look for faults on pairs that are not scored
#   sh container/sprint12.sh gates        the gates that come before scoring
#   sh container/sprint12.sh hidden       the first test, once
#   sh container/sprint12.sh later        the second test, once, and the tables of both
#   sh container/sprint12.sh library      the holes of the whole library, with no threshold
#   sh container/sprint12.sh tables       write the tables again from the recorded results
#
# The library, its image and its recorded hashes are those of container/sprint7.sh.
set -eu

root=$(cd "$(dirname "$0")/.." && pwd -P)
cache=$root/corpora/cache/sprint7

packages=$(cd "$root/../mathlib-v4.34.0-reuse/.lake/packages" && pwd -P)
older=$root/corpora/cache/sprint11

# run <cpus> <memory> <generated: ro|rw> <command>
run() {
    cpus=$1 memory=$2 generated=$3
    shift 3
    podman run --rm --network=none --read-only --read-only-tmpfs=false \
        --tmpfs=/tmp:rw,size=1g,mode=1777 --cap-drop=ALL --security-opt=no-new-privileges \
        --userns=keep-id --pids-limit=512 --cpus="$cpus" --memory="$memory" --memory-swap="$memory" \
        --volume="$root:/src:ro" --volume="$root/docs/generated:/src/docs/generated:$generated" \
        --volume="$cache:/cache:rw" --volume="$older:/older:rw" --env=CONSILEAN_SPRINT11_OLDER=/older \
        --volume=consilean-mathlib-v4.37.1:/mathlib:ro \
        --env=CONSILEAN_THREADS="$cpus" --env=PYTHONDONTWRITEBYTECODE=1 --env=PYTHONPATH=/src --env=HOME=/tmp \
        --env=CONSILEAN_SPRINT7_MATHLIB=/mathlib --env=CONSILEAN_SPRINT7_CACHE=/cache \
        localhost/consilean-sprint7:v4.37.1 "$@"
}

# old <cpus> <memory> <command>: the same on the older library, with its own Lean.
old() {
    cpus=$1 memory=$2
    shift 2
    podman run --rm --network=none --read-only --read-only-tmpfs=false \
        --tmpfs=/tmp:rw,size=1g,mode=1777 --cap-drop=ALL --security-opt=no-new-privileges \
        --userns=keep-id --pids-limit=512 --cpus="$cpus" --memory="$memory" --memory-swap="$memory" \
        --volume="$root:/src:ro" --volume="$older:/cache:rw" --volume="$packages:/mathlib/.lake/packages:ro" \
        --env=CONSILEAN_THREADS="$cpus" --env=PYTHONDONTWRITEBYTECODE=1 --env=PYTHONPATH=/src --env=HOME=/tmp \
        --env=CONSILEAN_SPRINT7_MATHLIB=/mathlib --env=CONSILEAN_SPRINT7_CACHE=/cache \
        localhost/consilean-sprint11:v4.34.0 "$@"
}

# both <command>: the two keys at once. Podman can fail when two containers start together.
both() {
    run 5 15g ro $main "$1" to_additive &
    sleep 5
    run 5 15g ro $main "$1" to_dual || { wait; exit 1; }
    wait $!
}

main="python -m consilean.anonhash.sprint12"
case "${1:-}" in
    extras)
        run 4 12g ro $main extras &
        sleep 5
        old 4 12g $main extras-older || { wait; exit 1; }
        wait $! ;;
    planted) run 4 8g ro $main planted ;;
    trial) if [ -n "${2:-}" ]; then run 8 24g ro $main trial "$2"; else both trial; fi ;;
    gates)
        run 5 15g ro $main gate-swapped &
        sleep 5
        run 5 15g ro $main gate-learned || { wait; exit 1; }
        wait $!
        run 1 4g rw $main gates ;;
    hidden) both measure-key ;;
    later)
        old 5 15g $main later-older to_additive &
        sleep 5
        old 5 15g $main later-older to_dual || { wait; exit 1; }
        wait $!
        run 8 24g ro $main later-newer
        run 1 4g rw $main measure ;;
    library)
        both library-key
        # Four searches at once for each key, so the keys take turns.
        run 8 26g ro $main library-exact to_additive
        run 8 26g ro $main library-exact to_dual
        run 1 4g rw $main library ;;
    tables) run 1 4g rw $main gates; run 1 4g rw $main measure; run 1 4g rw $main explain ;;
    *) echo "usage: sh container/sprint12.sh extras|planted|trial|gates|hidden|later|library|tables" >&2; exit 2 ;;
esac
