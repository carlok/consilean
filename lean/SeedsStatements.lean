import Mathlib

/-!
The constants in the statement of each theorem. Reads the names from `CONSILEAN_NAMES`. Writes to `CONSILEAN_OUT` the row number of
the theorem in that file and, after a tab, the constants. The same constants are listed for seeds by `SeedsEffort.lean`.
-/

open Lean

run_cmd do
  let some list ← IO.getEnv "CONSILEAN_NAMES" | throwError "CONSILEAN_NAMES is not set"
  let some out ← IO.getEnv "CONSILEAN_OUT" | throwError "CONSILEAN_OUT is not set"
  let row : Std.HashMap String Nat := Std.HashMap.ofList ((← IO.FS.lines list).mapIdx fun i n => (n, i)).toList
  let mut lines := #[]
  for (n, ci) in (← getEnv).constants.map₁ do
    if let some i := row[n.toString]? then
      lines := lines.push s!"{i}\t{" ".intercalate (ci.type.getUsedConstants.map toString).toList}"
  IO.FS.writeFile out ("\n".intercalate lines.toList ++ "\n")
