import Mathlib

/-!
Types of definitions before and after Mathlib's `to_dual` translation, for the random links of
Sprint 14. Reads names from `CONSILEAN_NAMES`. Writes `name<TAB>class<TAB>class of the translated type`
to `CONSILEAN_OUT`. Two types share a class if they are equal up to the names of variables and
of universe levels.
-/

open Lean Meta Mathlib.Tactic

set_option maxHeartbeats 0 in run_meta do
  let some list ← IO.getEnv "CONSILEAN_NAMES" | throwError "CONSILEAN_NAMES is not set"
  let some out ← IO.getEnv "CONSILEAN_OUT" | throwError "CONSILEAN_OUT is not set"
  let wanted := Std.HashSet.ofList (← IO.FS.lines list).toList
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun acc n _ => if wanted.contains n.toString then acc.push n else acc
  let mut classes : Std.HashMap Expr Nat := {}
  let mut lines := #[]
  for n in names.qsort (fun a b => a.toString < b.toString) do
    let some ci := env.find? n | continue
    let plain (e : Expr) : Expr :=
      e.instantiateLevelParams ci.levelParams ((List.range ci.levelParams.length).map fun k => .param (.num `u k))
    let turned ← try pure (some (← Translate.applyReplacementForall ToDual.data [] ci.type).1) catch _ => pure none
    let some turned := turned | continue
    let mut ids := #[]
    for e in [plain ci.type, plain turned] do
      let id := (classes[e]?).getD classes.size
      classes := classes.insert e id
      ids := ids.push id
    lines := lines.push s!"{n}\t{ids[0]!}\t{ids[1]!}"
  IO.FS.writeFile out ("\n".intercalate lines.toList ++ "\n")
