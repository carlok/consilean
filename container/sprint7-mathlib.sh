#!/bin/sh
# Runs in the container, with network. Fills the volume /mathlib with Mathlib at
# the pinned commit and its prebuilt oleans. Lake pins the dependencies from
# Mathlib's own manifest.
set -eu
repo=$1
revision=$2
cd /mathlib
if [ ! -d .git ]; then
    git init -q .
    git remote add origin "$repo"
fi
git fetch -q --depth 1 origin "$revision"
git checkout -q --detach FETCH_HEAD
test "$(git rev-parse HEAD)" = "$revision"
export HOME=/tmp MATHLIB_CACHE_DIR=/mathlib/.download
lake exe cache get
rm -rf /mathlib/.download
echo "$revision" > /mathlib/.consilean-revision
echo "Mathlib $revision is ready"
