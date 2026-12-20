#!/bin/sh
# The clean links of Sprint 13 that are still open, in two sections. See consilean/anonhash/openpairs.py.
#
#   sh container/open-pairs.sh fetch   compare with Mathlib's master and its open pull requests (network)
#   sh container/open-pairs.sh table   write the list again from the recorded comparison
#
# `fetch` reads public pages of GitHub, without an account. It needs corpora/cache/sprint7/h7.tsv.
set -eu

root=$(cd "$(dirname "$0")/.." && pwd -P)
cache=$root/corpora/cache/sprint7

# run <network> <command>
run() {
    network=$1
    shift
    podman run --rm --network="$network" --read-only --read-only-tmpfs=false \
        --tmpfs=/tmp:rw,size=1g,mode=1777 --cap-drop=ALL --security-opt=no-new-privileges \
        --userns=keep-id --pids-limit=256 --cpus=2 --memory=4g --memory-swap=4g \
        --volume="$root:/src:ro" --volume="$root/docs/generated:/src/docs/generated:rw" \
        --volume="$cache:/cache:ro" \
        --env=PYTHONDONTWRITEBYTECODE=1 --env=PYTHONPATH=/src --env=HOME=/tmp \
        --env=CONSILEAN_SPRINT7_CACHE=/cache --env=SSL_CERT_FILE=/cache/ca-certificates.crt \
        localhost/consilean-sprint7:v4.37.1 python -m consilean.anonhash.openpairs "$@"
}

case "${1:-}" in
    fetch)
        # The image that runs Python has no certificates. The one that fetches Mathlib has.
        podman run --rm --network=none localhost/consilean-sprint7-fetch:v4.37.1 \
            cat /etc/ssl/certs/ca-certificates.crt > "$cache/ca-certificates.crt"
        run bridge fetch
        run none table ;;
    table) run none table ;;
    *) echo "usage: sh container/open-pairs.sh fetch|table" >&2; exit 2 ;;
esac
