#!/bin/bash
# Venv, consilean, three Mathlib tags (source only), the two models. Can be run again: it does only what is missing.
set -euo pipefail
. "$(dirname "$0")/env.sh"
say() { echo "$(date -u '+%F %T') $*"; }
[ -x "$VENV/bin/python" ] || { say venv; python3 -m venv --system-site-packages "$VENV"; }
if [ ! -d $BASE/consilean/.git ]; then say clone consilean; git clone -q https://github.com/carlok/consilean $BASE/consilean; fi
git -C $BASE/consilean -c advice.detachedHead=false checkout -q 0bea1fe78338eefacc2942e517c1bcb682d14d6a
say "consilean $(git -C $BASE/consilean rev-parse HEAD)"
mkdir -p $BASE/mathlib
for tag in v4.34.0 v4.28.0 v4.37.1; do
  d=$BASE/mathlib/$tag
  if [ ! -e $d/.done ]; then
    say "mathlib $tag"; rm -rf $d
    git -c advice.detachedHead=false -c pack.threads=1 clone -q --depth 1 --branch $tag --single-branch https://github.com/leanprover-community/mathlib4 $d
    git -C $d rev-parse HEAD > $d/.done
  fi
  say "$tag $(cat $d/.done)"
done
say "packages"
"$VENV/bin/python" -m pip install -q --no-input transformers==4.57.6 tokenizers==0.22.2 peft==0.22.0 safetensors==0.8.0 huggingface_hub==0.36.2 accelerate==1.16.0 2>&1 | tail -5
"$VENV/bin/python" -m pip list --format=freeze 2>/dev/null | grep -iE '^(torch|transformers|tokenizers|peft|accelerate|safetensors|huggingface.hub|numpy)==' 
say "setup finished"
