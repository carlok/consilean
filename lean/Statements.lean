import Mathlib

/-! Pretty-prints declarations for the review sheet. Reads names from `CONSILEAN_NAMES`, one
per line, and writes `name<TAB>signature` to `CONSILEAN_OUT`, one line each. -/

open Lean

set_option maxHeartbeats 0 in run_meta do
  let some list ← IO.getEnv "CONSILEAN_NAMES" | throwError "CONSILEAN_NAMES is not set"
  let some out ← IO.getEnv "CONSILEAN_OUT" | throwError "CONSILEAN_OUT is not set"
  let wanted := Std.HashSet.ofList ((← IO.FS.lines list).toList.filter (· != ""))
  let found := (← getEnv).constants.fold (init := #[]) fun acc n _ => if wanted.contains n.toString then acc.push n else acc
  let mut lines := #[]
  for n in found do
    let text ← try pure ((← PrettyPrinter.ppSignature n).fmt.pretty (width := 1000000))
      catch _ => pure s!"{n} (the signature could not be printed)"
    let words := (text.split Char.isWhitespace).toList.map (·.toString) |>.filter (· != "")
    lines := lines.push s!"{n}\t{" ".intercalate words}"
  IO.FS.writeFile out ("\n".intercalate (lines.qsort (· < ·)).toList ++ "\n")
