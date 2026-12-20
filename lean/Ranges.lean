import Mathlib

/-!
Where every declaration of Mathlib stands in its source, for Sprint 15. Writes one line for each
constant with a range of its own:
`name<TAB>module<TAB>line<TAB>column<TAB>end line<TAB>end column<TAB>private or empty`.
Lines count from 1 and columns from 0, in characters. Declarations that an attribute makes share the
place of the attribute or of the declaration it stands on.
-/

open Lean

run_cmd do
  let some out ← IO.getEnv "CONSILEAN_OUT" | throwError "CONSILEAN_OUT is not set"
  let env ← getEnv
  let mut lines := #[]
  for (n, _) in env.constants.map₁ do
    let some i := env.getModuleIdxFor? n | continue
    let module := env.header.moduleNames[i.toNat]!
    unless (`Mathlib).isPrefixOf module do continue
    let some r := declRangeExt.find? (level := .server) env n | continue
    let r := r.range
    lines := lines.push s!"{n}\t{module}\t{r.pos.line}\t{r.pos.column}\t{r.endPos.line}\t{r.endPos.column}\t{if isPrivateName n then "private" else ""}"
  IO.FS.writeFile out ("\n".intercalate (lines.qsort (· < ·)).toList ++ "\n")
