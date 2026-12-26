import Lean

/-!
Seeds of Sprint 16: theorems made from two others by one rule. The definitions are the H17
amendments in `docs/PREREGISTRATION.md`. This file has the rules, the index and the one-step test.
The drivers are `SeedsMake.lean`, `SeedsHits.lean` and `SeedsGate.lean`.
-/

open Lean Meta

namespace Consilean.Seeds

/-- A theorem of the library, or a seed. `parents` are library theorems, with repetitions. -/
structure Fact where
  id : String
  levels : List Name
  type : Expr
  proof : Expr
  area : Name
  parents : Array String
  level : Nat
  /-- About nothing but logic, so neither parent of a seed. -/
  logic : Bool := false
  deriving Inhabited

/-- The changes of Sprint 17. Without them the rules are those of Sprint 16. -/
structure Rules where
  /-- Rewriting may give values to the variables of `a`. -/
  special : Bool := true
  /-- The one-step test may unfold ordinary definitions. -/
  unfold : Bool := true
  /-- Not one of the three changes of the plan. Both rules may unfold ordinary definitions while they make a seed. -/
  deep : Bool := false
  deriving Inhabited

structure Opened where
  proof : Expr
  args : Array Expr
  concl : Expr
  deriving Inhabited

/-- Every variable becomes a metavariable, and so does every universe parameter. -/
def flex (f : Fact) : MetaM Opened := do
  let us ← f.levels.mapM fun _ => mkFreshLevelMVar
  let (xs, _, concl) ← forallMetaTelescope (f.type.instantiateLevelParams f.levels us)
  return { proof := (f.proof.instantiateLevelParams f.levels us).beta xs, args := xs, concl }

/-- `α : Type u` or `β : α → Type v`, but not a proposition or a predicate. -/
def isTypeFamily (d : Expr) : MetaM Bool :=
  forallTelescope d fun _ s => return match s with
    | .sort l => !l.isZero
    | _ => false

/-- Types and their instances stay fixed, the other variables become metavariables, and so do instances about them.
With `all`, every variable stays fixed. -/
partial def withFixed {α : Type} (f : Fact) (all : Bool) (k : Array Expr → Opened → MetaM α) : MetaM α :=
  go f.type #[] #[]
where
  go (t : Expr) (xs fixed : Array Expr) : MetaM α := do
    match t with
    | .forallE n d b bi =>
      let d := d.instantiateRev xs
      if all || (bi.isInstImplicit && !d.hasExprMVar) || (← isTypeFamily d) then
        withLocalDecl n bi d fun x => go b (xs.push x) (fixed.push x)
      else
        go b (xs.push (← mkFreshExprMVar d (userName := n))) fixed
    | t => k fixed { proof := f.proof.beta xs, args := xs, concl := t.instantiateRev xs }

/-- Fill the instances that are still open. One that cannot be found stays as an assumption if it is about a variable. -/
def settle (args : Array Expr) : MetaM Unit := do
  for x in args do
    let .mvar m := x | continue
    if ← m.isAssigned then continue
    let t ← instantiateMVars (← m.getType)
    if (← isClass? t).isNone then continue
    let found ← try synthInstance? t catch _ => pure none
    match found with
    | some i => unless ← isDefEq x i do throwError "instance"
    | none => unless t.hasFVar || t.hasExprMVar do throwError "no instance"

/-- Close a proof over its variables. A hypothesis that occurs twice is kept once. -/
def close (e : Expr) (fixed : Array Expr) : MetaM (Option (List Name × Expr × Expr)) := do
  let r ← abstractMVars (← instantiateMVars e)
  let e ← instantiateMVars (← mkLambdaFVars fixed r.expr (usedOnly := true))
  if e.hasMVar || e.hasFVar then return none
  let some (type, proof) ← lambdaTelescope e fun xs body => do
      let mut keep := #[]
      let mut infos := #[]
      let mut dropped := #[]
      let mut by_ := #[]
      let mut known : Array (Expr × Expr) := #[]
      for x in xs do
        let t ← inferType x
        if ← isProp t then
          if let some (_, y) := known.find? (·.1 == t) then
            dropped := dropped.push x
            by_ := by_.push y
            continue
          known := known.push (t, x)
        keep := keep.push x
        infos := infos.push (if (← isClass? t).isSome then BinderInfo.instImplicit else .default)
      let body := body.replaceFVars dropped by_
      let concl ← Core.betaReduce (← instantiateMVars (← inferType body))
      if known.any (·.1 == concl) then return none
      let type ← mkForallFVars keep concl
      let proof ← mkLambdaFVars keep body
      return some (withInfos type infos.toList, withInfos proof infos.toList)
    | return none
  if type.hasFVar || proof.hasFVar || type.hasMVar || proof.hasMVar then return none
  let params := (collectLevelParams (collectLevelParams {} type) proof).params
  let fresh := (List.range params.size).map fun i => (`u).appendIndexAfter (i + 1)
  let us := fresh.map mkLevelParam
  return some (fresh, type.instantiateLevelParams params.toList us, proof.instantiateLevelParams params.toList us)
where
  withInfos : Expr → List BinderInfo → Expr
    | .forallE n d b _, i :: is => .forallE n d (withInfos b is) i
    | .lam n d b _, i :: is => .lam n d (withInfos b is) i
    | e, _ => e

abbrev Statement := List Name × Expr × Expr

/-- Rule 1: `b` proves hypothesis `i` of `a`. Types and instances of one of the two stay fixed. -/
def dischargeWith (a b : Fact) (i : Nat) (fixA : Bool) (deep : Bool := false) : MetaM (Option Statement) :=
  withTransparency (if deep then .default else .instances) do
    if fixA then
      withFixed a false fun fixed oa => do
        let some x := oa.args[i]? | return none
        let ok ← forallTelescope (← instantiateMVars (← inferType x)) fun ys h => do
          let ob ← flex b
          unless ← isDefEq h ob.concl do return false
          settle ob.args
          x.mvarId!.assign (← mkLambdaFVars ys (← instantiateMVars ob.proof))
          return true
        unless ok do return none
        close oa.proof fixed
    else
      withFixed b false fun fixed ob => do
        let oa ← flex a
        let some x := oa.args[i]? | return none
        let ok ← forallTelescope (← instantiateMVars (← inferType x)) fun ys h => do
          unless ← isDefEq h ob.concl do return false
          settle oa.args
          x.mvarId!.assign (← mkLambdaFVars ys (← instantiateMVars ob.proof))
          return true
        unless ok do return none
        close oa.proof fixed

/-- Rule 2: `b`, an equation or an equivalence, rewrites the conclusion of `a`. -/
def rewriteWith (a b : Fact) (symm : Bool) : MetaM (Option Statement) :=
  withFixed a true fun fixed oa => do
    let ob ← flex b
    let goal ← mkFreshExprMVar (mkConst ``True)
    let r ← goal.mvarId!.rewrite oa.concl ob.proof symm
    settle ob.args
    close (← mkAppM ``Eq.mp #[r.eqProof, oa.proof]) fixed

/-- Parts of a statement that a rule can rewrite, in the order in which they are met. -/
partial def parts (e : Expr) : Array Expr :=
  ((go e).run ({}, #[])).2.2
where
  go (e : Expr) : StateM (Std.HashSet Expr × Array Expr) Unit := do
    if (← get).1.contains e then return
    modify fun (seen, out) => (seen.insert e, out)
    match e with
    | .app .. =>
      unless e.hasLooseBVars do modify fun (seen, out) => (seen, out.push e)
      e.getAppArgs.forM go
    | .lam _ t b _ | .forallE _ t b _ => go t; go b
    | .mdata _ b => go b
    | .const .. => modify fun (seen, out) => (seen, out.push e)
    | _ => return

def sidesOf (e : Expr) : Option (Expr × Expr) :=
  match e with
  | .app (.app (.app (.const ``Eq _) _) l) r | .app (.app (.const ``Iff _) l) r => some (l, r)
  | _ => none

/-- Rule 2 with special values: part `k` of the conclusion of `a` is unified with one side of `b`, and then every copy of it
is rewritten. Types and instances of one of the two stay fixed. -/
def rewriteAt (a b : Fact) (symm : Bool) (k : Nat) (fixA : Bool) (deep : Bool := false) : MetaM (Option Statement) := do
  if fixA then withFixed a false fun fixed oa => do go fixed oa (← flex b) else withFixed b false fun fixed ob => do go fixed (← flex a) ob
where
  go (fixed : Array Expr) (oa ob : Opened) : MetaM (Option Statement) := do
    let some e := (parts oa.concl)[k]? | return none
    let some (l, r) := sidesOf ob.concl | return none
    unless ← withTransparency (if deep then .default else .instances) (isDefEq e (if symm then r else l)) do return none
    withReducibleAndInstances do
      settle oa.args
      settle ob.args
    let goal ← mkFreshExprMVar (mkConst ``True)
    let r ← goal.mvarId!.rewrite (← instantiateMVars oa.concl) (← instantiateMVars ob.proof) symm
    close (← mkAppM ``Eq.mp #[r.eqProof, oa.proof]) fixed

/-! ### One step -/

/-- Does `f` prove `goal` in one step, with instances found and other hypotheses among those at hand? -/
def proves (f : Fact) (goal : Expr) (rules : Rules := {}) : MetaM Bool :=
  withoutModifyingState <| withTransparency (if rules.unfold then .default else .instances) do
    let o ← flex f
    unless ← isDefEq o.concl goal do return false
    -- An instance about something unknown waits until the hypotheses have said what it is.
    for wait in [true, false] do
      for x in o.args do
        let m := x.mvarId!
        if ← m.isAssigned then continue
        let t ← instantiateMVars (← m.getType)
        if (← isClass? t).isSome then
          if wait && t.hasExprMVar then continue
          let some i ← synthInstance? t | return false
          unless ← isDefEq x i do return false
        else if ← isProp t then
          let mut found := false
          for d in ← getLCtx do
            if d.isImplementationDetail then continue
            if ← isDefEq d.type t then
              m.assign d.toExpr
              found := true
              break
          unless found do return false
    return !(← instantiateMVars o.proof).hasExprMVar

/-- A limit in thousands of heartbeats. Out of time and every other failure give `other`. -/
def limited {α : Type} (n : Nat) (other : α) (x : MetaM α) : MetaM α := do
  let start ← IO.getNumHeartbeats
  tryCatchRuntimeEx (withTheReader Core.Context (fun c => { c with initHeartbeats := start, maxHeartbeats := n * 1000 }) x)
    fun _ => return other

structure Index where
  facts : Array Fact := #[]
  /-- By conclusion. -/
  concl : DiscrTree Nat := {}
  /-- By either side of an equation or equivalence. True: read from right to left. -/
  sides : DiscrTree (Nat × Bool) := {}
  deriving Inhabited

structure Keys where
  concl : Option (Array DiscrTree.Key) := none
  sides : Array (Array DiscrTree.Key × Bool) := #[]
  deriving Inhabited

def isOpenKey (ks : Array DiscrTree.Key) : Bool :=
  match (ks[0]? : Option DiscrTree.Key) with
  | some .star | some .other | some (.fvar ..) | none => true
  | _ => false

def keysOf (f : Fact) : MetaM Keys := limited 20000 {} do
  let o ← flex f
  let path (e : Expr) := DiscrTree.mkPath e
  let c ← path o.concl
  let mut sides := #[]
  let pair := match o.concl with
    | .app (.app (.app (.const ``Eq _) _) l) r | .app (.app (.const ``Iff _) l) r => some (l, r)
    | _ => none
  if let some (l, r) := pair then
    for (e, symm) in [(l, false), (r, true)] do
      let k ← path e
      unless isOpenKey k do sides := sides.push (k, symm)
  return { concl := if isOpenKey c then none else some c, sides }

def Index.add (ix : Index) (f : Fact) (k : Keys) : Index :=
  let i := ix.facts.size
  { facts := ix.facts.push f
    concl := match k.concl with
      | some c => ix.concl.insertKeyValue c i
      | none => ix.concl
    sides := k.sides.foldl (fun t (c, symm) => t.insertKeyValue c (i, symm)) ix.sides }

/-- The theorem of the index that proves `type` in one step, if there is one. `skip` is left out. -/
def Index.oneStep (ix : Index) (type : Expr) (skip : String → Bool := fun _ => false) : MetaM (Option Nat) :=
  forallTelescope type fun _ goal => do
    for i in ← ix.concl.getMatch goal do
      let f := ix.facts[i]!
      if skip f.id then continue
      if ← limited 5000 false (proves f goal) then return some i
    return none

/-- Every fact of the index that proves `type` in one step. -/
def Index.allSteps (ix : Index) (type : Expr) : MetaM (Array Nat) :=
  forallTelescope type fun _ goal => do
    (← ix.concl.getMatch goal).filterM fun i => limited 5000 false (proves ix.facts[i]! goal)

/-! ### Work in parallel -/

/-- Runs `x` in a state of its own. -/
def isolated {α : Type} (x : MetaM α) : CoreM (IO (Except String α)) := do
  let context ← readThe Core.Context
  let state ← getThe Core.State
  return do
    match ← ((approxDefEq x).run'.toIO { context with cancelTk? := none } { state with messages := {} } : IO _).toBaseIO with
    | .ok (a, _) => return .ok a
    | .error e => return .error (toString e)

/-- `jobs` jobs on `threads` threads. Each takes the next one. The unifier gets the settings that `rw` and `exact` use, since those
of `MetaM.run` are stricter. -/
def inParallel {α : Type} [Inhabited α] (threads jobs : Nat) (job : Nat → MetaM α) : CoreM (Array α) := do
  let next ← IO.mkRef 0
  let context ← readThe Core.Context
  let state ← getThe Core.State
  let worker : IO (Array (Nat × α)) := do
    let mut out := #[]
    repeat
      let i ← next.modifyGet fun i => (i, i + 1)
      if i ≥ jobs then break
      let (a, _) ← (approxDefEq (job i)).run'.toIO { context with cancelTk? := none, maxHeartbeats := 0 } { state with messages := {} }
      out := out.push (i, a)
    return out
  let tasks ← (List.range threads).mapM fun _ => IO.asTask (prio := .dedicated) worker
  let mut all : Array α := Array.replicate jobs default
  for t in tasks do
    for (i, a) in ← IO.ofExcept t.get do all := all.set! i a
  return all

def chunk : Nat := 1000

def buildIndex (threads : Nat) (facts : Array Fact) : CoreM Index := do
  let keys := (← inParallel threads ((facts.size + chunk - 1) / chunk) fun i =>
    (facts.extract (i * chunk) ((i + 1) * chunk)).mapM keysOf).flatten
  let mut ix : Index := {}
  for h : i in [0:facts.size] do ix := ix.add facts[i] keys[i]!
  return ix

/-- `Mathlib.Algebra.Group.Basic` to `Algebra`. -/
def areaOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => match env.header.moduleNames[i.toNat]!.components with
    | `Mathlib :: a :: _ => a
    | m :: _ => m
    | [] => .anonymous
  | none => .anonymous

/-- Theorems of these modules are about nothing but logic. They are no parents and are not planted. -/
def logicModules : List Name :=
  [`Init.Prelude, `Init.Core, `Init.Classical, `Init.Ext, `Init.ByCases, `Init.SimpLemmas, `Init.PropLemmas, `Batteries.Logic,
   `Mathlib.Logic.Basic, `Mathlib.Logic.ExistsUnique, `Mathlib.Logic.Function.Basic]

def isLogic (env : Environment) (n : Name) : Bool :=
  (env.getModuleIdxFor? n).any fun i => logicModules.contains env.header.moduleNames[i.toNat]!

/-- The theorems named in a file. -/
def readFacts (path : System.FilePath) : CoreM (Array Fact) := do
  let env ← getEnv
  let wanted := Std.HashSet.ofList (← IO.FS.lines path).toList
  let mut facts := #[]
  for (n, ci) in env.constants.map₁ do
    if let .thmInfo v := ci then
      if wanted.contains n.toString then
        facts := facts.push { id := n.toString, levels := v.levelParams, type := v.type, proof := mkConst n (v.levelParams.map mkLevelParam),
                              area := areaOf env n, parents := #[n.toString], level := 0, logic := isLogic env n }
  return facts.qsort (·.id < ·.id)

/-- Appends a line to the file named by `CONSILEAN_LOG`. What a command prints is shown only when it ends. -/
def say (text : String) : IO Unit := do
  let some path ← IO.getEnv "CONSILEAN_LOG" | return
  let handle ← IO.FS.Handle.mk path .append
  handle.putStrLn s!"{(← IO.monoMsNow) / 1000}\t{text}"
  handle.flush

/-! ### Drawing -/

/-- The largest statement kept, in nodes of its tree. -/
def largest : Nat := 1500

def pick {α : Type} (g : IO.Ref StdGen) (xs : Array α) : MetaM (Option α) := do
  if xs.isEmpty then return none
  let i ← g.modifyGet fun s => randNat s 0 (xs.size - 1)
  return xs[i]?

def coin (g : IO.Ref StdGen) : MetaM Bool := g.modifyGet fun s => let (n, s) := randNat s 0 1; (n == 1, s)

/-- Not a theorem that is already in `a`, and from another top-level folder if that is asked for. -/
def isPartner (b a : Fact) (crossed : Bool) : Bool :=
  !b.logic && (b.area != a.area || !crossed) && !a.parents.contains b.id

/-- Four tries to find a partner. `crossed` asks for one from another top-level folder. -/
def tries : Nat := 4

/-- The hypotheses of `a` that rule 1 can discharge. -/
def hypotheses (a : Fact) : MetaM (Array Nat) := withoutModifyingState do
  let oa ← flex a
  (Array.range oa.args.size).filterM fun i => do
    let t ← inferType oa.args[i]!
    return (← isProp t) && (← isClass? t).isNone

/-- The theorems that may discharge hypothesis `i` of `a`, by the index. -/
def dischargers (ix : Index) (a : Fact) (i : Nat) : MetaM (Array Nat) := withoutModifyingState do
  let oa ← flex a
  forallTelescope (← instantiateMVars (← inferType oa.args[i]!)) fun _ h => do
    if isOpenKey (← DiscrTree.mkPath h) then return #[]
    ix.concl.getUnify h

def countParts (a : Fact) : MetaM Nat := withFixed a false fun _ oa => return (parts oa.concl).size

/-- The theorems with a side that may be part `k` of the conclusion of `a`, by the index. True: from right to left. -/
def rewriters (ix : Index) (a : Fact) (k : Nat) : MetaM (Array (Nat × Bool)) := withFixed a false fun _ oa => do
  let some e := (parts oa.concl)[k]? | return #[]
  if isOpenKey (← DiscrTree.mkPath e) then return #[]
  ix.sides.getUnify e

def drawDischarge (ix : Index) (a : Fact) (crossed : Bool) (g : IO.Ref StdGen) : MetaM (String × Option (Fact × Statement)) := do
  let some i ← pick g (← hypotheses a) | return ("no hypothesis", none)
  let found := (← dischargers ix a i).filter fun j => isPartner ix.facts[j]! a crossed
  if found.isEmpty then return ("no partner", none)
  let fixA ← coin g
  for _ in [0:tries] do
    let some j ← pick g found | break
    for side in [fixA, !fixA] do
      if let some s ← limited 20000 none (dischargeWith a ix.facts[j]! i side) then return ("made", some (ix.facts[j]!, s))
  return ("does not fit", none)

def drawRewrite (ix : Index) (a : Fact) (crossed : Bool) (g : IO.Ref StdGen) : MetaM (String × Option (Fact × Statement)) := do
  let all := Array.range (← countParts a)
  let mut found : Array (Nat × Bool) := #[]
  let mut k := 0
  for _ in [0:tries] do
    let some k' ← pick g all | break
    k := k'
    found := (← rewriters ix a k).filter fun (j, _) => isPartner ix.facts[j]! a crossed
    unless found.isEmpty do break
  if found.isEmpty then return ("no partner", none)
  let fixA ← coin g
  for _ in [0:tries] do
    let some (j, symm) ← pick g found | break
    for side in [fixA, !fixA] do
      if let some s ← limited 20000 none (rewriteAt a ix.facts[j]! symm k side) then return ("made", some (ix.facts[j]!, s))
  return ("does not fit", none)

/-- Does `simp` prove it? -/
def bySimp (ctx : Simp.Context) (procs : Simp.SimprocsArray) (type : Expr) : MetaM Bool :=
  limited 5000 false <| forallTelescope type fun _ goal => do
    let (r, _) ← simp goal ctx procs
    return r.expr.isTrue

/-- What `simp` knows without help. -/
def simpSetup : MetaM (Simp.Context × Simp.SimprocsArray) := do
  return (← Simp.mkContext (simpTheorems := #[← getSimpTheorems]) (congrTheorems := ← getSimpCongrTheorems), #[← Simp.getSimprocs])

/-- The filters for a statement: why it is dropped, or nothing. -/
def dropped (lib : Index) (simpCtx : Simp.Context) (procs : Simp.SimprocsArray) (type : Expr) : MetaM (Option String) := do
  if type.sizeWithoutSharing > largest then return some "too large"
  if let some _ ← lib.oneStep type then return some "one step"
  if ← bySimp simpCtx procs type then return some "simp"
  return none

structure Made where
  fact : Fact
  row : String
  deriving Inhabited

/-- One draw. The first part says what became of it. -/
def draw (lib : Index) (simpCtx : Simp.Context) (procs : Simp.SimprocsArray) (from_ : Array Fact) (level : Nat) (id : String)
    (g : IO.Ref StdGen) : MetaM (String × Option Made) := do
  let some a ← pick g from_ | return ("no parent", none)
  let crossed ← coin g
  let rewriting ← coin g
  let (what, found) ← if rewriting then drawRewrite lib a crossed g else drawDischarge lib a crossed g
  let some (b, levels, type, proof) := found | return (what, none)
  if let some why ← dropped lib simpCtx procs type then return (why, none)
  let fact : Fact := { id, levels, type, proof, area := a.area, parents := a.parents ++ b.parents, level }
  let rule := if rewriting then "rewrite" else "discharge"
  return ("kept", some { fact, row := "\t".intercalate [id, toString level, rule, if crossed then "1" else "0", a.area.toString, b.area.toString,
    toString type.sizeWithoutSharing, "|".intercalate fact.parents.toList] })

/-- Statements and proofs in the format of compiled files. -/
def saveFacts (path : System.FilePath) (facts : Array Fact) : IO Unit := do
  let constants := facts.map fun f => ConstantInfo.thmInfo { name := f.id.toName, levelParams := f.levels, type := f.type, value := f.proof }
  saveModuleData path `Seeds
    { isModule := false, imports := #[], constNames := constants.map (·.name), constants, extraConstNames := #[], entries := #[] }

/-- Can `f` be the first parent of a seed? -/
def isParent (env : Environment) (f : Fact) : Bool :=
  !f.logic && !Linter.isDeprecated env f.id.toName &&
    (env.getModuleIdxFor? f.id.toName).any fun i => env.header.moduleNames[i.toNat]!.getRoot == `Mathlib

/-! ### From known parents -/

/-- A seed made on purpose, and the chance that a draw from its first parent makes it. -/
structure Built where
  fact : Fact
  rule : String
  chance : Float
  deriving Inhabited

/-- Every seed that random drawing can make from `a` and then `b`. -/
def allOf (ix : Index) (a b : Fact) : MetaM (Array Built) := do
  let mut out := #[]
  let made (s : Statement) (rule : String) (chance : Float) : Built :=
    { fact := { id := "", levels := s.1, type := s.2.1, proof := s.2.2, area := a.area, parents := a.parents ++ b.parents, level := a.level + 1 }, rule, chance }
  -- Half of the draws take any partner, half only one from another folder.
  let share (found : Array Nat) : Float :=
    let any := (found.filter fun j => isPartner ix.facts[j]! a false).size
    let far := (found.filter fun j => isPartner ix.facts[j]! a true).size
    0.5 / any.toFloat + if b.area != a.area then 0.5 / far.toFloat else 0
  let hyps ← hypotheses a
  for i in hyps do
    let found ← dischargers ix a i
    unless found.any (fun j => ix.facts[j]!.id == b.id) && isPartner b a false do continue
    for side in [true, false] do
      if let some s ← limited 20000 none (dischargeWith a b i side) then
        out := out.push (made s "discharge" (0.25 / hyps.size.toFloat * share found))
  let n ← countParts a
  for k in [0:n] do
    let found ← rewriters ix a k
    for symm in [false, true] do
      unless found.any (fun (j, m) => m == symm && ix.facts[j]!.id == b.id) && isPartner b a false do continue
      for side in [true, false] do
        if let some s ← limited 20000 none (rewriteAt a b symm k side) then
          out := out.push (made s "rewrite" (0.25 / n.toFloat * share (found.map (·.1))))
  return out

def shard (lib : Index) (parents : Array Fact) (draws : Array Nat) (deadline : Nat) (out : String) (number : Nat) : MetaM Nat := do
  if ← System.FilePath.pathExists s!"{out}/{number}.tsv" then return 0
  let (simpCtx, procs) ← simpSetup
  let g ← IO.mkRef (mkStdGen (number * 1000003))
  let mut below := parents
  let mut all : Array Made := #[]
  let mut counts : Std.HashMap String Nat := {}
  let mut seen : Std.HashSet Expr := {}
  for h : l in [0:draws.size] do
    let mut here : Array Fact := #[]
    for k in [0:draws[l]] do
      if (← IO.monoMsNow) > deadline then return 0
      let id := s!"Seed.{number}.{l + 1}.{k}"
      let run := draw lib simpCtx procs below (l + 1) id g
      let (what, made) ← limited 200000 ("failed", none) (withoutModifyingState run)
      let mut what := what
      if let some m := made then
        if seen.contains m.fact.type then what := "seen" else
          seen := seen.insert m.fact.type
          here := here.push m.fact
          all := all.push m
      let key := s!"{l + 1}\t{what}"
      counts := counts.insert key ((counts.getD key 0) + 1)
    below := here
  saveFacts s!"{out}/{number}.olean" (all.map (·.fact))
  IO.FS.writeFile s!"{out}/{number}.counts" ("\n".intercalate ((counts.toList.map fun (k, n) => s!"{k}\t{n}").mergeSort (· ≤ ·)) ++ "\n")
  -- Last, since it marks the shard as done.
  IO.FS.writeFile s!"{out}/{number}.tsv" ("\n".intercalate (all.map (·.row)).toList ++ "\n")
  return all.size

end Consilean.Seeds
