#!/bin/bash
# The plan's word-search code, unchanged, on v4.34.0.
set -euo pipefail
. "$(dirname "$0")/env.sh"
cd $BASE/consilean
time "$VENV/bin/python" $JOB/scripts/stage0_word_search.py $BASE/mathlib/v4.34.0
echo "stage 0 finished"
