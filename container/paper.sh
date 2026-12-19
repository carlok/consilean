#!/bin/sh
# Builds paper/mirrors.pdf in Podman, without network access.
#
#   sh container/paper.sh
#
# The first step reads the numbers from docs/generated. The second needs an image with TeX Live
# (booktabs, hyperref, lmodern, microtype). Name another one with CONSILEAN_TEX_IMAGE.
set -eu

root=$(cd "$(dirname "$0")/.." && pwd -P)
podman run --rm --network=none --read-only --cap-drop=ALL --security-opt=no-new-privileges --userns=keep-id \
    --volume="$root:/src:ro" --volume="$root/paper:/src/paper:rw" --env=PYTHONDONTWRITEBYTECODE=1 --env=PYTHONPATH=/src \
    localhost/consilean-sprint7:v4.37.1 python -m consilean.anonhash.paper
podman run --rm --network=none --read-only --cap-drop=ALL --security-opt=no-new-privileges --userns=keep-id --user="$(id -u)" \
    --tmpfs=/tmp:rw,size=256m,mode=1777 --env=HOME=/tmp --env=SOURCE_DATE_EPOCH=1797638400 --env=FORCE_SOURCE_DATE=1 \
    --volume="$root/paper:/paper:rw" --workdir=/paper --entrypoint=sh "${CONSILEAN_TEX_IMAGE:-localhost/soup-tex:latest}" -c '
    for pass in 1 2 3; do
        pdflatex -interaction=nonstopmode -halt-on-error -output-directory=/tmp mirrors.tex > /tmp/out || { tail -40 /tmp/out; exit 1; }
    done
    grep -E "undefined|Overfull" /tmp/mirrors.log || true
    cp /tmp/mirrors.pdf /paper/mirrors.pdf'
echo "wrote paper/mirrors.pdf"
