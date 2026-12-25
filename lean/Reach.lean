import Mathlib

/-!
What each constant uses that an older Mathlib does not have by name, for Sprint 16. Reads the older names from
`CONSILEAN_NAMES`. Writes to `CONSILEAN_OUT` one line for every other constant, cells apart by tabs: its name,
the constants of its type, an empty cell, the constants of its value. Proofs count as values.
-/

open Lean

run_cmd do
  let some list ← IO.getEnv "CONSILEAN_NAMES" | throwError "CONSILEAN_NAMES is not set"
  let some out ← IO.getEnv "CONSILEAN_OUT" | throwError "CONSILEAN_OUT is not set"
  let older := Std.HashSet.ofList (← IO.FS.lines list).toList
  let mut lines := #[]
  for (n, ci) in (← getEnv).constants.map₁ do
    let name := n.toString
    if older.contains name then continue
    let used (e : Expr) := (e.getUsedConstants.map toString).toList
    let value := ((ci.value? (allowOpaque := true)).map used).getD []
    lines := lines.push ("\t".intercalate (name :: used ci.type ++ "" :: value))
  IO.FS.writeFile out ("\n".intercalate (lines.qsort (· < ·)).toList ++ "\n")
