import Mathlib

/-!
Where the axioms of a generated proof come from. Reads names from `CONSILEAN_NAMES`, and the
declarations from the `.olean` named by `CONSILEAN_MADE`. Writes to `CONSILEAN_OUT`, for every constant of the library
that a generated proof uses directly: `generated<TAB>constant<TAB>its axioms`.
-/

open Lean

run_cmd do
  let some list ← IO.getEnv "CONSILEAN_NAMES" | throwError "CONSILEAN_NAMES is not set"
  let some made ← IO.getEnv "CONSILEAN_MADE" | throwError "CONSILEAN_MADE is not set"
  let some out ← IO.getEnv "CONSILEAN_OUT" | throwError "CONSILEAN_OUT is not set"
  let wanted := Std.HashSet.ofList (← IO.FS.lines list).toList
  let (data, _) ← readModuleData made
  let mut lines := #[]
  for ci in data.constants do
    if wanted.contains ci.name.toString then
      for c in ci.getUsedConstantsAsSet do
        if (← getEnv).contains c then
          let axioms ← collectAxioms c
          lines := lines.push s!"{ci.name}\t{c}\t{" ".intercalate (axioms.map toString).toList}"
  IO.FS.writeFile out ("\n".intercalate lines.toList ++ "\n")
