#!/bin/sh
# Entry point of Sprints 7 to 10. The host runs Podman and nothing else.
#
#   sh container/sprint7.sh image      build the images (network)
#   sh container/sprint7.sh mathlib    fill the Mathlib volume at the pin (network)
#   sh container/sprint7.sh test       the whole test suite, with Lean and Mathlib
#   sh container/sprint7.sh smoke      the checks before scale
#   sh container/sprint7.sh measure    hash Mathlib and write docs/generated/sprint7-*
#   sh container/sprint7.sh ceiling    write docs/generated/sprint8-ceiling.md from the recorded hashes
#   sh container/sprint7.sh gates8     Sprint 8: the gates that come before scoring
#   sh container/sprint7.sh measure8   Sprint 8: score every recipe, once
#   sh container/sprint7.sh gates9     Sprint 9: the gates that come before scoring
#   sh container/sprint7.sh measure9   Sprint 9: score the recipes in recipes/, once
#   sh container/sprint7.sh explore9   Sprint 9: why restatement pairs agree, from the recorded hashes
#   sh container/sprint7.sh gates10    Sprint 10: the gates that come before scoring
#   sh container/sprint7.sh measure10  Sprint 10: hide 1,000 twins and look for them, once
#   sh container/sprint7.sh holes10    Sprint 10: look for holes in the whole library
#   sh container/sprint7.sh explore10  Sprint 10: split the filled holes, from the recorded files
set -eu
root=$(cd "$(dirname "$0")/.." && pwd -P)
image=localhost/consilean-sprint7:v4.37.1
fetch=localhost/consilean-sprint7-fetch:v4.37.1
volume=consilean-mathlib-v4.37.1
pin=$root/corpora/mathlib-sprint7.toml
command=${1:-}

build() {
    podman build --ignorefile "$root/container/sprint7.ignore" \
        -f "$root/container/sprint7.Containerfile" "$@" "$root"
}

value() {
    sed -n "s/^$1 = \"\(.*\)\"\$/\1/p" "$pin"
}

source=ro
cpus=4
memory=16g
case "$command" in
    image) build --target fetch -t "$fetch"; build -t "$image"; exit 0 ;;
    mathlib)
        podman volume create --ignore "$volume"
        exec podman run --rm --cap-drop=ALL --security-opt=no-new-privileges \
            --volume="$volume:/mathlib:rw" "$fetch" \
            sh /opt/sprint7-mathlib.sh "$(value repo)" "$(value revision)" ;;
    # The deselected test starts Podman itself, which a container cannot do.
    test) shift; set -- python -m pytest -p no:cacheprovider \
        --deselect tests/test_corpus_build.py::test_endpoint_module_imports_from_the_read_only_corpus "$@" ;;
    smoke) set -- python -m consilean.anonhash.cli smoke ;;
    measure) set -- python -m consilean.anonhash.cli measure; source=rw ;;
    ceiling) set -- python -m consilean.anonhash.cli ceiling; source=rw ;;
    gates8|measure8|gates9|measure9|explore9) set -- python -m consilean.anonhash.cli "$command"; source=rw ;;
    gates10|measure10|holes10|explore10) set -- python -m consilean.anonhash.cli "$command"; source=rw; cpus=8; memory=26g ;;
    *) echo "usage: sh container/sprint7.sh image|mathlib|test|smoke|measure|ceiling|gates8|measure8|gates9|measure9|explore9|gates10|measure10|holes10|explore10" >&2; exit 2 ;;
esac

cache=$root/corpora/cache/sprint7
mkdir -p "$cache"
memory=${CONSILEAN_SPRINT7_MEMORY:-$memory}

# Writable: the cache, /tmp, and for `measure` the generated tables.
exec podman run --rm --network=none --read-only --read-only-tmpfs=false \
    --tmpfs=/tmp:rw,size=1g,mode=1777 --cap-drop=ALL --security-opt=no-new-privileges \
    --userns=keep-id --pids-limit=512 --cpus="$cpus" --memory="$memory" --memory-swap="$memory" \
    --volume="$root:/src:ro" \
    --volume="$root/docs/generated:/src/docs/generated:$source" \
    --volume="$cache:/cache:rw" \
    --volume="$volume:/mathlib:ro" \
    --env=CONSILEAN_THREADS="$cpus" --env=PYTHONDONTWRITEBYTECODE=1 --env=PYTHONPATH=/src --env=HOME=/tmp \
    --env=CONSILEAN_SPRINT7_MATHLIB=/mathlib --env=CONSILEAN_SPRINT7_CACHE=/cache \
    "$image" "$@"
