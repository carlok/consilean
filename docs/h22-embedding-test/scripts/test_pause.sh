#!/bin/bash
# On a small sample: training and embedding leave on PAUSE, resume, and give the same vectors as an uninterrupted run. Leaves at once if the real PAUSE appears.
. "$(dirname "$0")/env.sh"; cd $JOB/scripts
export CONSILEAN_TEST=$BASE/test CONSILEAN_DEV=cuda; T=$CONSILEAN_TEST; P=$VENV/bin/python; rm -rf $T; mkdir -p $T/vectors $T/out
$P - <<PY
import json, random
B="/home/consilean/"; d=json.load(open(B+"vectors/documents.json")); r=random.Random(5); json.dump(r.sample(d,12000), open(B+"test/vectors/documents.json","w")); json.dump(r.sample(d,100), open(B+"test/vectors/queries.json","w"))
t=json.load(open(B+"vectors/training-pairs.json")); json.dump({"training":t["training"][:640],"held_out":t["held_out"][:64]}, open(B+"test/vectors/training-pairs.json","w"))
PY
cp $JOB/out/training-counts.json $T/out/
interrupted() { # waits for the text $1 in log $2, touches PAUSE, reports how long the process takes to leave
  for i in $(seq 120); do grep -q "$1" $2 && break; sleep 0.5; done; sleep $4; touch $T/PAUSE; s=$(date +%s.%N); wait $3; rc=$?; echo "$2: code $rc after $(echo "$(date +%s.%N) - $s" | bc 2>/dev/null || $P -c "import time;print(round(time.time()-$s,1))") s"; rm -f $T/PAUSE; }
$P train.py > $T/train1.log 2>&1 & interrupted "'step': 0" $T/train1.log $! 14
$P train.py > $T/train2.log 2>&1; echo "train again: code $?"; grep -E "resumed|held_out|finished" $T/train1.log $T/train2.log | cut -c1-200; ls -la $T/out/lora-B
$P embed.py B > $T/e1.log 2>&1 & interrupted "documents 0" $T/e1.log $! 1.5; ls $T/vectors/B
$P embed.py B > $T/e2.log 2>&1; echo "embed again: code $?"; mv $T/vectors/B $T/vectors/B1; $P embed.py B > $T/e3.log 2>&1
$P - <<PY
import numpy as np
for f in ("documents","queries"):
    a,b=(np.load(f"/home/consilean/test/vectors/{x}/{f}.npy") for x in ("B","B1")); print(f, a.shape, "identical after the interruption:", np.array_equal(a,b))
PY
grep -h tokens/s $T/e3.log | cut -c1-120; cat $T/vectors/B/done.json; echo "TEST END"
