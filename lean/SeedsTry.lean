import Mathlib
import Seeds

/-!
Sprint 17: the changes of the generator on the hidden theorems of Sprint 16, which are known by now. Reads rows of rule,
theorem, A and B from `CONSILEAN_PLANTED`, and the names of all these theorems from `CONSILEAN_NAMES`. Writes to `CONSILEAN_OUT`
one line each: rule, theorem, A, B, whether A or B is general logic, and for each set of changes the seeds made and
whether one of them proves the theorem.
-/

open Lean Meta Consilean.Seeds

/-- Every seed that the rule makes from `a` and `b`. -/
def allFrom (a b : Fact) (rule : String) (rules : Rules) : MetaM (Array Statement) := do
  let mut out := #[]
  if rule == "discharge" then
    let n ← forallTelescope a.type fun xs _ => return xs.size
    for i in [0:n] do for fixA in [true, false] do
      if let some s ← limited 20000 none (dischargeWith a b i fixA rules.deep) then out := out.push s
  else
    for symm in [false, true] do
      if let some s ← limited 20000 none (rewriteWith a b symm) then out := out.push s
    if rules.special then
      let n ← withFixed a true fun _ oa => return (parts oa.concl).size
      for symm in [false, true] do for k in [0:n] do for fixA in [true, false] do
        if let some s ← limited 20000 none (rewriteAt a b symm k fixA rules.deep) then out := out.push s
  return out

set_option maxHeartbeats 0 in
run_meta do
  let get (n : String) : MetaM String := do
    let some v ← IO.getEnv n | throwError "{n} is not set"
    return v
  let threads := (← get "CONSILEAN_THREADS").toNat!
  let env ← getEnv
  let facts : Std.HashMap String Fact := (← readFacts (← get "CONSILEAN_NAMES")).foldl (fun m f => m.insert f.id f) {}
  let rows := (← IO.FS.lines (← get "CONSILEAN_PLANTED")).map fun l => (l.splitOn "\t").toArray
  let tried : List Rules := [⟨false, false, false⟩, ⟨true, false, false⟩, ⟨false, true, false⟩, ⟨true, true, false⟩, ⟨true, true, true⟩]
  let lines ← inParallel threads rows.size fun i => do
    let r := rows[i]!
    let (some t, some a, some b) := (facts[r[1]!]?, facts[r[2]!]?, facts[r[3]!]?) | return "\t".intercalate (r.toList.take 4) ++ "\tabsent"
    let mut cells := (r.toList.take 4) ++ [if isLogic env a.id.toName || isLogic env b.id.toName then "logic" else "-"]
    for rules in tried do
      let seeds ← withoutModifyingState (allFrom a b r[0]! rules)
      let ok ← seeds.anyM fun (levels, type, proof) =>
        limited 20000 false <| forallTelescope t.type fun _ goal =>
          proves { id := "", levels, type, proof, area := .anonymous, parents := #[], level := 1 } goal rules
      cells := cells ++ [s!"{seeds.size}:{if ok then "yes" else "no"}"]
    return "\t".intercalate cells
  IO.FS.writeFile (← get "CONSILEAN_OUT") (String.join (lines.map (· ++ "\n")).toList)
