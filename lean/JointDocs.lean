import Mathlib
import Joint

/-!
Theorems of Mathlib with a description in words that pass the checks of form. They are mixed into the lists for reading, to see whether the grades mean
anything. Reads the names of the theorems from `CONSILEAN_NAMES`. Writes names and sizes to `CONSILEAN_OUT`.
-/

open Lean Meta Consilean.Seeds

set_option maxHeartbeats 0 in
run_meta do
  let get (n : String) : MetaM String := do
    let some v ← IO.getEnv n | throwError "{n} is not set"
    return v
  let env ← getEnv
  let mut found := #[]
  for f in ← readFacts (← get "CONSILEAN_NAMES") do
    if isParent env f && f.type.sizeWithoutSharing ≤ short then
      if (← findDocString? env f.id.toName).isSome then found := found.push f
  let described := found
  let forms ← inParallel (← get "CONSILEAN_THREADS").toNat! described.size fun i => formOf described[i]!.type
  let good := (described.zip forms).filter (·.2 == "ok")
  IO.FS.writeFile (← get "CONSILEAN_OUT") (String.join (good.map fun (f, _) => s!"{f.id}\t{f.type.sizeWithoutSharing}\n").toList)
  say s!"{good.size} of {described.size} described theorems have a good form"
