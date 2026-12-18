import Mathlib
import Mathlib.Tactic.DuplicateDecls

/-! Writes the groups of theorems that `Mathlib.Tactic.DuplicateDecls` reports, with its own
filters. One group per line, names separated by tabs. The path is in `CONSILEAN_OUT`. -/

open Lean Mathlib.Tactic.DuplicateDecls

-- The function behind `lintDuplicateDeclarations`, which only returns a message.
open private duplicateDeclarations from Mathlib.Tactic.DuplicateDecls

set_option maxHeartbeats 0 in run_meta do
  let some out ← IO.getEnv "CONSILEAN_OUT" | throwError "CONSILEAN_OUT is not set"
  let groups ← duplicateDeclarations .theorems
  let lines := groups.map fun names => "\t".intercalate ((names.map (·.toString)).qsort (· < ·)).toList
  IO.FS.writeFile out ("\n".intercalate (lines.qsort (· < ·)).toList ++ "\n")
