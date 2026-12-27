import Mathlib
import Joint

/-!
Puts chosen seeds into one compiled file. Reads their names from `CONSILEAN_CHOSEN` and the shards from the folder `CONSILEAN_SEEDS`. Writes
the file `CONSILEAN_OUT`.
-/

open Lean Meta Consilean.Seeds

set_option maxHeartbeats 0 in
run_meta do
  let get (n : String) : MetaM String := do
    let some v ← IO.getEnv n | throwError "{n} is not set"
    return v
  let names ← IO.FS.lines (← get "CONSILEAN_CHOSEN")
  let seeds ← readSeeds (← get "CONSILEAN_SEEDS") (Std.HashSet.ofList names.toList)
  let found := names.filterMap (seeds[·]?)
  if found.size < names.size then throwError "{names.size - found.size} of {names.size} seeds are missing"
  saveFacts (← get "CONSILEAN_OUT") found
  say s!"gathered {found.size} seeds"
