#!/bin/sh
# Entry point of Sprint 11. Every command runs in Podman without network access.
#
#   sh container/sprint11.sh image    put the older Lean into the Sprint 7 image
#   sh container/sprint11.sh prepare  hash the older library and write its statements
#   sh container/sprint11.sh gates    the gates that come before the finder runs
#   sh container/sprint11.sh measure  run the finder on the older library and score it, once
#   sh container/sprint11.sh score    score the recorded holes again, without running the finder
#
# The older Mathlib is ../mathlib-v4.34.0-reuse, mounted read-only. The newer one, its image and
# its recorded hashes are those of container/sprint7.sh.
set -eu

root=$(cd "$(dirname "$0")/.." && pwd -P)
packages=$(cd "$root/../mathlib-v4.34.0-reuse/.lake/packages" && pwd -P)
older=$root/corpora/cache/sprint11
newer=$root/corpora/cache/sprint7
mkdir -p "$older"

# run <older|newer> <cpus> <memory> <generated: ro|rw> <command>
run() {
    side=$1 cpus=$2 memory=$3 generated=$4
    shift 4
    if [ "$side" = older ]; then
        image=localhost/consilean-sprint11:v4.34.0
        set -- --volume="$older:/cache:rw" --volume="$packages:/mathlib/.lake/packages:ro" "$image" "$@"
    else
        image=localhost/consilean-sprint7:v4.37.1
        set -- --volume="$newer:/cache:rw" --volume="$older:/older:rw" --volume=consilean-mathlib-v4.37.1:/mathlib:ro \
            --env=CONSILEAN_SPRINT11_OLDER=/older "$image" "$@"
    fi
    podman run --rm --network=none --read-only --read-only-tmpfs=false \
        --tmpfs=/tmp:rw,size=1g,mode=1777 --cap-drop=ALL --security-opt=no-new-privileges \
        --userns=keep-id --pids-limit=512 --cpus="$cpus" --memory="$memory" --memory-swap="$memory" \
        --volume="$root:/src:ro" --volume="$root/docs/generated:/src/docs/generated:$generated" \
        --env=CONSILEAN_THREADS="$cpus" --env=PYTHONDONTWRITEBYTECODE=1 --env=PYTHONPATH=/src --env=HOME=/tmp \
        --env=CONSILEAN_SPRINT7_MATHLIB=/mathlib --env=CONSILEAN_SPRINT7_CACHE=/cache "$@"
}

main="python -m consilean.anonhash.sprint11"
case "${1:-}" in
    image)
        podman build --network=none --pull=never --ignorefile "$root/container/sprint7.ignore" \
            -f "$root/container/sprint11.Containerfile" -t localhost/consilean-sprint11:v4.34.0 "$root" ;;
    prepare) run older 8 24g ro $main prepare ;;
    gates)
        # The two sides do not depend on each other. Podman can fail when two containers start at once.
        run older 5 15g ro $main gates-older &
        sleep 5
        run newer 5 15g ro $main gates-newer || { wait; exit 1; }
        wait $!
        run newer 1 4g rw $main gates ;;
    measure)
        run older 8 24g ro $main measure-older
        run newer 8 24g rw $main measure ;;
    score) run newer 8 24g rw $main measure ;;
    *) echo "usage: sh container/sprint11.sh image|prepare|gates|measure|score" >&2; exit 2 ;;
esac
