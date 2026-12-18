import Mathlib
import Mathlib.Tactic.DuplicateDecls

/-! Says why two theorems have one statement. Reads pairs of names from `CONSILEAN_NAMES`,
separated by a tab, and writes `name<TAB>name<TAB>statements<TAB>reason<TAB>signature` to
`CONSILEAN_OUT`. The reasons are the filters of `Mathlib.Tactic.DuplicateDecls`, in this
order: deprecated, alias, metaprogramming name, private name, none. -/

open Lean Meta Mathlib.Tactic.DuplicateDecls

open private isAlias from Mathlib.Tactic.DuplicateDecls

set_option maxHeartbeats 0 in
run_meta do
  let some list ← IO.getEnv "CONSILEAN_NAMES" | throwError "CONSILEAN_NAMES is not set"
  let some out ← IO.getEnv "CONSILEAN_OUT" | throwError "CONSILEAN_OUT is not set"
  let env ← getEnv
  let constants := env.constants.fold (init := (∅ : Std.HashMap String Name)) fun m n _ => m.insert n.toString n
  let mut lines := #[]
  for line in ← IO.FS.lines list do
    let [left, right] := line.splitOn "\t" | continue
    let (some a, some b) := (constants[left]?, constants[right]?) | throwError "unknown pair {line}"
    let (ca, cb) := (← getConstInfo a, ← getConstInfo b)
    let type := cb.type.instantiateLevelParams cb.levelParams (ca.levelParams.map .param)
    let statements ←
      if ca.type == type then pure "identical"
      else if ← withReducibleAndInstances (isDefEq ca.type type) then pure "equal after unfolding instances"
      else if ← isDefEq ca.type type then pure "equal"
      else pure "not equal"
    let either (p : Name → Bool) : Bool := p a || p b
    let reason :=
      if either (Linter.isDeprecated env) then "deprecated"
      else if isAlias ca || isAlias cb then "alias"
      else if either (·.isMetaprogramming) then "metaprogramming name"
      else if either isPrivateName then "private name"
      else "none"
    let signature ← if reason != "none" then pure "" else
      try pure ((← PrettyPrinter.ppSignature a).fmt.pretty (width := 1000000)) catch _ => pure ""
    let words := (signature.split Char.isWhitespace).toList.map (·.toString) |>.filter (· != "")
    lines := lines.push ("\t".intercalate [left, right, statements, reason, " ".intercalate words])
  IO.FS.writeFile out ("\n".intercalate lines.toList ++ "\n")
