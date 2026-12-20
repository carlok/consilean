import Mathlib

/-!
Which of some names each constant of Mathlib uses, for Sprint 15. Reads the names from `CONSILEAN_NAMES`.
A name below one of them, such as a projection or a constructor, is reported too. Writes to `CONSILEAN_OUT`,
for each constant that uses any: `name<TAB>used in its type<TAB>used in its value`, names apart by spaces.
Proofs count as values.
-/

open Lean

/-- The name itself, or one above it, is wanted. -/
partial def isBelow (wanted : Std.HashSet String) (n : Name) : Bool :=
  !n.isAnonymous && (wanted.contains n.toString || isBelow wanted n.getPrefix)

run_cmd do
  let some list ← IO.getEnv "CONSILEAN_NAMES" | throwError "CONSILEAN_NAMES is not set"
  let some out ← IO.getEnv "CONSILEAN_OUT" | throwError "CONSILEAN_OUT is not set"
  let wanted := Std.HashSet.ofList (← IO.FS.lines list).toList
  let env ← getEnv
  let mut near : NameSet := {}
  for (n, _) in env.constants.map₁ do
    if isBelow wanted n then near := near.insert n
  let mut lines := #[]
  for (n, ci) in env.constants.map₁ do
    let some i := env.getModuleIdxFor? n | continue
    unless (`Mathlib).isPrefixOf env.header.moduleNames[i.toNat]! do continue
    let pick (e : Expr) : String := " ".intercalate ((e.getUsedConstants.filter near.contains).map toString).toList
    let inType := pick ci.type
    let inValue := ((ci.value? (allowOpaque := true)).map pick).getD ""
    if inType != "" || inValue != "" then lines := lines.push s!"{n}\t{inType}\t{inValue}"
  IO.FS.writeFile out ("\n".intercalate (lines.qsort (· < ·)).toList ++ "\n")
