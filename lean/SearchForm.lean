import Mathlib
import Search

/-!
Sprint 21, gate 1: what the checks of form say about real theorems. Reads the names of the theorems from `CONSILEAN_NAMES`.
Writes to `CONSILEAN_OUT`, for every theorem of Mathlib that can be a parent and is short enough, its name and `ok` or its faults.
-/

open Lean Meta Consilean.Seeds

set_option maxHeartbeats 0 in
run_meta do
  let get (n : String) : MetaM String := do
    let some v ← IO.getEnv n | throwError "{n} is not set"
    return v
  let env ← getEnv
  let facts := (← readFacts (← get "CONSILEAN_NAMES")).filter fun f => isParent env f && f.type.sizeWithoutSharing ≤ short
  -- Every k-th one, so that this ends soon. The names are sorted, so no folder is left out.
  let step := max 1 (facts.size / (← get "CONSILEAN_MOST").toNat!)
  let some_ := (Array.range (facts.size / step)).map fun i => facts[i * step]!
  let forms ← inParallel (← get "CONSILEAN_THREADS").toNat! some_.size fun i => formOf some_[i]!.type
  IO.FS.writeFile (← get "CONSILEAN_OUT") (String.join ((some_.zip forms).map fun (f, s) => s!"{f.id}\t{s}\n").toList)
  say s!"form of {some_.size} theorems of {facts.size}"
