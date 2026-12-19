#!/bin/sh
# Entry point of Sprint 13. Every command runs in Podman without network access.
#
#   sh container/sprint13.sh planted       the planted definitions
#   sh container/sprint13.sh trial <seed> [--strict]
#                                          hide entries of the older key and learn them back
#   sh container/sprint13.sh gates         before either test
#   sh container/sprint13.sh tests         both tests, once, side by side
#   sh container/sprint13.sh explain       exploratory: why links were missed
#   sh container/sprint13.sh library       the real run on the newer library
#   sh container/sprint13.sh sift          exploratory: separate the doubtful links of the real run
#   sh container/sprint13.sh tables        write the tables again from recorded results
#
# The libraries, their images and their recorded hashes are those of container/sprint12.sh.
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

# old <cpus> <memory> <command>: the same on the older library, with its own Lean. An empty folder
# covers the caches of the repository, so no file of the newer library can be read.
old() {
    cpus=$1 memory=$2
    shift 2
    podman run --rm --network=none --read-only --read-only-tmpfs=false \
        --tmpfs=/tmp:rw,size=1g,mode=1777 --cap-drop=ALL --security-opt=no-new-privileges \
        --userns=keep-id --pids-limit=512 --cpus="$cpus" --memory="$memory" --memory-swap="$memory" \
        --volume="$root:/src:ro" --tmpfs=/src/corpora/cache:ro,size=1m,notmpcopyup --volume="$older:/cache:rw" --volume="$packages:/mathlib/.lake/packages:ro" \
        --env=CONSILEAN_THREADS="$cpus" --env=PYTHONDONTWRITEBYTECODE=1 --env=PYTHONPATH=/src --env=HOME=/tmp \
        --env=CONSILEAN_SPRINT7_MATHLIB=/mathlib --env=CONSILEAN_SPRINT7_CACHE=/cache \
        localhost/consilean-sprint11:v4.34.0 "$@"
}

main="python -m consilean.anonhash.sprint13"
last=5  # The seed of the last trial.
case "${1:-}" in
    planted) run 4 8g ro $main planted ;;
    trial) shift; old 5 15g $main trial "$@" ;;
    gates)
        run 4 8g ro $main planted
        old 5 15g $main gate-trial "$last" &
        sleep 5
        run 5 15g ro $main gate-finder to_additive || { wait; exit 1; }
        wait $!
        run 5 15g ro $main gate-finder to_dual
        run 1 4g rw $main gates ;;
    tests)
        run 5 15g ro $main holes &
        sleep 5
        { old 5 15g $main links-older && run 2 8g ro $main links-score &&
            old 5 15g $main twins-older && run 5 15g ro $main twins-score; } || { wait; exit 1; }
        wait $!
        run 1 4g rw $main measure ;;
    explain) old 2 12g $main explain-older; run 2 12g rw $main explain ;;
    library)
        run 5 15g ro $main library-links to_additive &
        sleep 5
        run 5 15g ro $main library-links to_dual || { wait; exit 1; }
        wait $!
        # Four searches at once for each key, so the keys take turns.
        for key in to_additive to_dual; do run 8 26g ro $main library-exact $key; done
        run 1 4g rw $main library ;;
    sift)
        old 2 12g python -m consilean.anonhash.sift rests-older &
        sleep 5
        run 2 12g ro python -m consilean.anonhash.sift rests || { wait; exit 1; }
        wait $!
        run 1 4g rw python -m consilean.anonhash.sift table ;;
    tables) for part in gates measure library; do run 1 4g rw $main $part; done ;;
    *) echo "usage: sh container/sprint13.sh planted|trial <seed>|gates|tests|explain|library|sift|tables" >&2; exit 2 ;;
esac
