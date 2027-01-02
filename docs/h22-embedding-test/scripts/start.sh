#!/bin/bash
# New machine, everything in one go: setup, models, stage 0 again (stops if the numbers differ), the saved state, then the run from where it stopped.
set -euo pipefail
. "$(dirname "$0")/env.sh"; cd $JOB; say() { echo "$(date -u '+%F %T') $*"; }
state() { say "$1"; echo "{\"state\": \"$1\", \"done\": {}, \"card_seconds\": 1545}" > start-state.json; }
trap 'state failed' ERR
state "setup"; bash scripts/setup.sh > logs/setup-2.log 2>&1
state "models"; "$VENV/bin/python" scripts/download_models.py Qwen3-Embedding-0.6B Qwen3-Embedding-4B > logs/models-2.log 2>&1
state "stage 0"; bash scripts/stage0.sh > logs/stage0-2.log 2>&1
for n in "1 41 " "5 75 " "10 93 " "50 125 " "100 135 "; do grep -q "^$n" logs/stage0-2.log; done
{ "$VENV/bin/python" -m pip freeze; "$VENV/bin/python" -V; cat /proc/driver/nvidia/version; uname -r; } > logs/versions-second-machine.txt 2>/dev/null
state "waiting for the saved state"
for i in $(seq 180); do [ -e checkpoint/all-sent ] && break; sleep 10; done
mkdir -p $BASE/vectors; cat checkpoint/part.* > $BASE/vectors/train-checkpoint.pt; for f in documents training-pairs; do gunzip -c resume/$f.json.gz > $BASE/vectors/$f.json; done; cp resume/queries.json $BASE/vectors/
(cd $BASE/vectors && sha256sum -c $JOB/resume/SHA256SUMS); rm -rf checkpoint
state "started"; exec "$VENV/bin/python" scripts/run.py all >> logs/run-all.log 2>&1
