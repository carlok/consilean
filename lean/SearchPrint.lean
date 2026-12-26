import Mathlib
import Search

/-!
Prints statements in one style, with neutral names for the variables. Reads names from `CONSILEAN_CHOSEN`, of seeds in the compiled
files of the folder `CONSILEAN_SEEDS` or of theorems of the library. Writes them in the same order to `CONSILEAN_OUT`, numbered and without their names.
-/

open Lean Meta Consilean.Seeds

set_option maxHeartbeats 0 in
run_meta do
  let get (n : String) : MetaM String := do
    let some v ← IO.getEnv n | throwError "{n} is not set"
    return v
  let names ← IO.FS.lines (← get "CONSILEAN_CHOSEN")
  let seeds ← readSeeds (← get "CONSILEAN_SEEDS") (Std.HashSet.ofList names.toList)
  let mut out := #[]
  for n in names do
    let type? := (seeds[n]?.map (·.type)) <|> ((← getEnv).find? n.toName |>.map (·.type))
    let some type := type? | throwError "{n} is missing"
    out := out.push s!"{out.size + 1}. {← printed type}\n\n"
  IO.FS.writeFile (← get "CONSILEAN_OUT") (String.join out.toList)
