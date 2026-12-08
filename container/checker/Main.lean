import Lean
import Lean.Util.CollectAxioms

/-!
# consilean-check

Facts about one compiled bridge module, as JSON on stdout. No verdict: the
bridge rules are applied in Python (`consilean/agents/rules.py`).

    consilean-check <module> <left endpoint> <right endpoint>

The module is imported without running initializers. It is untrusted input.
Kernel replay of its declarations is a separate step (`leanchecker`).
-/

open Lean Meta

namespace ConsileanCheck

/-- Libraries that cannot depend on a LeanFrontier constant. The walks stop there. -/
def libraryRoots : List Name :=
  [`Init, `Std, `Lean, `Lake, `Mathlib, `Batteries, `Aesop, `Qq, `ProofWidgets,
   `Plausible, `ImportGraph, `LeanSearchClient]

structure Ctx where
  env : Environment
  bridgeModule : Name

def moduleOf (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  env.header.moduleNames[idx.toNat]?

def isLibrary (m : Name) : Bool := libraryRoots.contains m.getRoot

def isInit (m : Name) : Bool := m.getRoot == `Init

/-- Constants a declaration mentions: its type, its value, and an inductive's constructors. -/
def mentions (ci : ConstantInfo) : Array Name := Id.run do
  let mut out := ci.type.getUsedConstants
  match ci with
  | .defnInfo v => out := out ++ v.value.getUsedConstants
  | .thmInfo v => out := out ++ v.value.getUsedConstants
  | .opaqueInfo v => out := out ++ v.value.getUsedConstants
  | .inductInfo v => out := out ++ v.ctors.toArray
  | _ => pure ()
  return out

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

/-- Everything reachable from `start`, descending only into the bridge module and
LeanFrontier. Library constants are recorded and not entered. -/
partial def closure (ctx : Ctx) (start : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[start]
  while h : stack.size > 0 do
    let n := stack[stack.size - 1]
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := ctx.env.find? n | continue
    let enter := match moduleOf ctx.env n with
      | some m => m == ctx.bridgeModule || !isLibrary m
      | none => true
    if enter then
      for c in mentions ci do
        unless seen.contains c do stack := stack.push c
  return seen

/-- The glue walk of a transfer. Descend into the bridge module, except
`Consilean.bridge`. Every other constant must be a statement constant or from `Init`. -/
partial def glue (ctx : Ctx) (statement : NameSet) (start : Name) : Array Name × Bool := Id.run do
  let mut seen : NameSet := {}
  let mut bad : Array Name := #[]
  let mut usesBridge := false
  let some ci := ctx.env.find? start | return (#[start], false)
  let mut stack : Array Name := mentions ci
  while h : stack.size > 0 do
    let n := stack[stack.size - 1]
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    if n == `Consilean.bridge then
      usesBridge := true
      continue
    let m := moduleOf ctx.env n
    if m == some ctx.bridgeModule then
      if let some c := ctx.env.find? n then
        for d in mentions c do
          unless seen.contains d do stack := stack.push d
      continue
    if statement.contains n then continue
    if let some m := m then
      if isInit m then continue
    bad := bad.push n
  return (bad, usesBridge)

def constSet (e : Expr) : NameSet :=
  e.getUsedConstants.foldl (fun s n => s.insert n) {}

/-- Closed propositions inside a statement, other than the statement itself,
`True`, and `False`. A subterm is closed if it has no loose bound variable. -/
partial def closedProps (root : Expr) : MetaM (Array Expr) := do
  let found ← IO.mkRef (#[] : Array Expr)
  let rec visit (e : Expr) (isRoot : Bool) : MetaM Unit := do
    let e := e.consumeMData
    if !isRoot && !e.hasLooseBVars && !e.hasFVar && !e.hasMVar then
      if e.isConstOf ``True || e.isConstOf ``False then return
      if (← try isProp e catch _ => pure false) then
        found.modify (·.push e)
        return
    match e with
    | .app f a => visit f false; visit a false
    | .lam _ t b _ => visit t false; visit b false
    | .forallE _ t b _ => visit t false; visit b false
    | .letE _ t v b _ => visit t false; visit v false; visit b false
    | .proj _ _ s => visit s false
    | _ => pure ()
  visit root true
  found.get

/-- Instantiate a constant's type with fresh universe metavariables. -/
def freshType (n : Name) : MetaM Expr := do
  let ci ← getConstInfo n
  let us ← ci.levelParams.mapM fun _ => mkFreshLevelMVar
  return ci.type.instantiateLevelParams ci.levelParams us

def typeMatches (n : Name) (expected : Expr) : MetaM Bool := do
  unless (← getEnv).contains n do return false
  let actual ← freshType n
  withReducible <| isDefEq actual expected

structure Shape where
  shape : String
  dataBinder : Bool
  refuteLeft : Option Expr
  refuteRight : Option Expr

/-- `∀ x̄, L ↔ R` is `iff`. `∀ x̄, L → R` with `L` a proposition is `imp`. -/
def shapeOf (type : Expr) : MetaM Shape :=
  forallTelescope type fun xs body => do
    let anyData (vs : Array Expr) : MetaM Bool :=
      vs.anyM fun x => do return !(← isProp (← inferType x))
    let body := body.consumeMData
    if body.isAppOfArity ``Iff 2 then
      let l := body.getArg! 0
      let r := body.getArg! 1
      return { shape := "iff", dataBinder := ← anyData xs,
               refuteLeft := some (mkNot (← mkForallFVars xs l)),
               refuteRight := some (mkNot (← mkForallFVars xs r)) }
    if h : xs.size > 0 then
      let last := xs[xs.size - 1]
      let lastType ← inferType last
      if (← isProp lastType) && !body.containsFVar last.fvarId! then
        let vs := xs.pop
        return { shape := "imp", dataBinder := ← anyData vs,
                 refuteLeft := none,
                 refuteRight := some (mkNot (← mkForallFVars vs body)) }
    return { shape := "other", dataBinder := ← anyData xs, refuteLeft := none, refuteRight := none }

def nameJson (ns : Array Name) : Json :=
  Json.arr ((ns.qsort Name.lt).map fun n => Json.str n.toString)

def facts (ctx : Ctx) (left right : Name) : MetaM Json := do
  let env := ctx.env
  let some idx := env.header.moduleNames.idxOf? ctx.bridgeModule
    | throwError "module {ctx.bridgeModule} is not loaded"
  let names := env.header.moduleData[idx]!.constNames
  let constants ← names.mapM fun n => do
    let ci ← getConstInfo n
    return Json.mkObj [
      ("name", n.toString), ("kind", kindOf ci),
      ("internal", n.isInternal), ("matcher", Meta.isMatcherCore env n),
      ("unsafe", ci.isUnsafe), ("partial", ci.isPartial)]
  let endpoint (n : Name) : Json := Json.mkObj [
    ("name", n.toString), ("found", env.contains n),
    ("module", match moduleOf env n with | some m => m.toString | none => "")]
  let hasBridge := env.contains `Consilean.bridge
  let bridgeType ← if hasBridge then some <$> freshType `Consilean.bridge else pure none
  let leftType ← freshType left
  let rightType ← freshType right
  let mut statement := constSet (← instantiateMVars leftType) |>.append (constSet (← instantiateMVars rightType))
  if let some t := bridgeType then statement := statement.append (constSet (← instantiateMVars t))
  -- Expected types of the fixed declarations.
  let mut expected : Array (Name × Expr) := #[
    (`Consilean.to_right, ← mkArrow leftType rightType),
    (`Consilean.to_left, ← mkArrow rightType leftType)]
  let mut bridgeJson := Json.mkObj [("present", false)]
  if let some t := bridgeType then
    let s ← shapeOf t
    let closed ← closedProps (← instantiateMVars t)
    bridgeJson := Json.mkObj [
      ("present", true), ("shape", s.shape), ("data_binder", s.dataBinder),
      ("closed_props", Json.arr (← closed.mapM fun e => return Json.str (toString (← ppExpr e))))]
    expected := expected.push (`Consilean.gen_left, ← mkArrow t leftType)
    expected := expected.push (`Consilean.gen_right, ← mkArrow t rightType)
    if let some e := s.refuteLeft then expected := expected.push (`Consilean.refute_left, e)
    if let some e := s.refuteRight then expected := expected.push (`Consilean.refute_right, e)
  let mut decls : Array (String × Json) := #[]
  for n in names do
    if n.isInternal || Meta.isMatcherCore env n then continue
    let ci ← getConstInfo n
    let reach := closure ctx n
    let lfModules := reach.toArray.filterMap fun c => do
      let m ← moduleOf env c
      if m.getRoot == `LeanFrontier then some m else none
    let lfModules := lfModules.foldl (fun s m => s.insert m) ({} : NameSet)
    let axioms ← collectAxioms n
    let (nonGlue, usesBridge) := glue ctx statement n
    let typeOk ← match expected.find? (·.1 == n) with
      | some (_, e) => (some <$> typeMatches n e : MetaM (Option Bool))
      | none => pure none
    decls := decls.push (n.toString, Json.mkObj [
      ("kind", kindOf ci),
      ("axioms", nameJson axioms),
      ("uses_left", reach.contains left),
      ("uses_right", reach.contains right),
      ("leanfrontier_modules", nameJson lfModules.toArray),
      ("non_glue", nameJson nonGlue),
      ("uses_bridge", usesBridge),
      ("type_ok", match typeOk with | some b => Json.bool b | none => Json.null)])
  return Json.mkObj [
    ("module", ctx.bridgeModule.toString),
    ("left", endpoint left), ("right", endpoint right),
    ("constants", Json.arr constants),
    ("declarations", Json.mkObj decls.toList),
    ("bridge", bridgeJson)]

end ConsileanCheck

open ConsileanCheck in
def main (args : List String) : IO UInt32 := do
  let [modName, left, right] := args
    | IO.eprintln "usage: consilean-check <module> <left endpoint> <right endpoint>"; return 2
  initSearchPath (← findSysroot)
  let module := modName.toName
  let left := left.toName
  let right := right.toName
  let env ← importModules #[{ module }] {} (trustLevel := 0)
  for n in [left, right] do
    unless env.contains n do
      IO.println (Json.mkObj [("error", s!"unknown endpoint {n}")]).compress
      return 3
  let ctx : ConsileanCheck.Ctx := { env, bridgeModule := module }
  let coreCtx : Core.Context := { fileName := "<consilean-check>", fileMap := default, maxHeartbeats := 0 }
  let (json, _) ← ((facts ctx left right).run' {} {}).toIO coreCtx { env }
  IO.println json.compress
  return 0
