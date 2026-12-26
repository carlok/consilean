import Steer

/-!
The one-step test with its proof written down. `proves` in `Seeds.lean` says that a theorem proves a goal, and nobody looks at the proof.
Lean's unifier may put a question about universes off, and `proves` does not ask for the answer. So it can say yes where there is no proof.
Here the question is asked, the proof is built, and the kernel has the last word. Added after the draws of Sprint 20, when one seed was seen to
"prove" 49 later theorems.
-/

open Lean Meta

namespace Consilean.Seeds

/-- The proof of `goal` that `proves` has in mind, or nothing. -/
def proofBy (f : Fact) (goal : Expr) : MetaM (Option Expr) :=
  withoutModifyingState <| withTransparency .default do
    let o ← flex f
    unless ← isDefEq o.concl goal do return none
    for wait in [true, false] do
      for x in o.args do
        let m := x.mvarId!
        if ← m.isAssigned then continue
        let t ← instantiateMVars (← m.getType)
        if (← isClass? t).isSome then
          if wait && t.hasExprMVar then continue
          let some i ← synthInstance? t | return none
          unless ← isDefEq x i do return none
        else if ← isProp t then
          let mut found := false
          for d in ← getLCtx do
            if d.isImplementationDetail then continue
            if ← isDefEq d.type t then
              m.assign d.toExpr
              found := true
              break
          unless found do return none
    unless ← processPostponed (mayPostpone := false) do return none
    let proof ← instantiateMVars o.proof
    if proof.hasExprMVar then return none
    -- A universe that nothing depends on can be any.
    return some (proof.replaceLevel fun | .mvar _ => some .zero | _ => none)

/-- Does the kernel accept `value` as a proof of `type`? -/
def accepted (env : Environment) (type value : Expr) : Bool :=
  let levels := (collectLevelParams (collectLevelParams {} type) value).params.toList
  !type.hasMVar && !value.hasMVar && !value.hasFVar &&
    (env.addDeclCore 0 1000 (.thmDecl { name := `Consilean.Seeds.asked, levelParams := levels, type, value }) none).isOk

/-- Does `f` prove the closed statement `type` in one step, with a proof that the kernel accepts? -/
def reallyProves (env : Environment) (f : Fact) (type : Expr) : MetaM Bool := limited 10000 false do
  let some value ← forallTelescope type fun xs goal => do
      let some p ← proofBy f goal | return none
      some <$> mkLambdaFVars xs p | return false
  return accepted env type value

/-- An index by the coarse shape of the conclusion. -/
def coarseIndex (threads : Nat) (facts : Array Fact) : CoreM Index := do
  let keys := (← inParallel threads ((facts.size + chunk - 1) / chunk) fun i =>
    (facts.extract (i * chunk) ((i + 1) * chunk)).mapM fun f => limited 20000 {} do
      let k ← DiscrTree.mkPath (← coarse (← flex f).concl)
      return ({ concl := if isOpenKey k then none else some k } : Keys)).flatten
  let mut ix : Index := {}
  for h : i in [0:facts.size] do ix := ix.add facts[i] keys[i]!
  return ix

/-- The theorem of a coarse index that really proves `type` in one step, if there is one. -/
def coarseStep (env : Environment) (ix : Index) (type : Expr) : MetaM (Option String) := do
  let found ← forallTelescope type fun _ goal => do ix.concl.getMatch (← coarse goal)
  for i in found do
    if ← reallyProves env ix.facts[i]! type then return some ix.facts[i]!.id
  return none

end Consilean.Seeds
