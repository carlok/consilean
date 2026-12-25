import Mathlib
import Holes

/-! Writes the statements of the theorems named in `CONSILEAN_NAMES` to `CONSILEAN_OUT`, as text that an older Lean can read. -/

open Lean

unsafe def writeLater : CoreM Unit := do
  let some list ← IO.getEnv "CONSILEAN_NAMES" | throwError "CONSILEAN_NAMES is not set"
  let some out ← IO.getEnv "CONSILEAN_OUT" | throwError "CONSILEAN_OUT is not set"
  let wanted := Std.HashSet.ofList (← IO.FS.lines list).toList
  let mut statements := #[]
  for (n, ci) in (← getEnv).constants.map₁ do
    if wanted.contains n.toString then statements := statements.push (n, ci.levelParams, ci.type)
  Consilean.Holes.writeStatements out statements

@[implemented_by writeLater] opaque writeLaterSafe : CoreM Unit

run_cmd Elab.Command.liftCoreM writeLaterSafe
