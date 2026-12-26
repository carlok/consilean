import Steer

/-!
Sprint 21: a search for theorems that nobody has stated. The rules, the index and the one-step test are those of `Seeds.lean`.
Here nothing is compared with later theorems. Every seed is saved, and cheap checks of its form come first.
The drivers are `SearchForm.lean`, `SearchDraw.lean`, `SearchSift.lean` and `SearchPrint.lean`.
-/

open Lean Meta

namespace Consilean.Seeds

/-- The longest statement that is looked at, in nodes of its tree. -/
def short : Nat := 150

/-! ### Faults of form -/

/-- Modules about tactics, machine numbers and the inside of programs. -/
def technicalModules : List Name :=
  [`Mathlib.Tactic, `Mathlib.Meta, `Mathlib.Util, `Mathlib.Lean, `Lean, `Init.Grind, `Init.Omega, `Init.Meta, `Init.Data.Range,
   `Init.Data.Iterators, `Init.Data.SInt, `Init.Data.UInt, `Init.Data.BitVec, `Init.Data.Slice, `Std.Tactic, `Std.Time, `Std.Data.Iterators,
   `Std.Sat, `Batteries.Tactic, `Batteries.Lean, `Batteries.Util]

def isTechnical (env : Environment) (n : Name) : Bool :=
  [``Nat.ble, ``Nat.blt].contains n ||
    (env.getModuleIdxFor? n).any fun i => technicalModules.any (·.isPrefixOf env.header.moduleNames[i.toNat]!)

/-- The result of a function type, without looking inside definitions. -/
def resultOf : Expr → Expr
  | .forallE _ _ b _ => resultOf b
  | .mdata _ b => resultOf b
  | e => e

/-- A class that is no proposition. -/
def isDataClass (env : Environment) (n : Name) : Bool :=
  isClass env n && match (env.find? n).map (resultOf ·.type) with
    | some (.sort l) => !l.isZero
    | _ => false

/-- The classes whose data an instance of `cls` carries, `cls` among them. -/
partial def carried (env : Environment) (cls : Name) : NameSet := go {} [cls]
where
  go (seen : NameSet) : List Name → NameSet
    | [] => seen
    | c :: rest =>
      if seen.contains c || !isDataClass env c then go seen rest
      else
        let seen := seen.insert c
        if !isStructure env c then go seen rest
        else
          let above := (getStructureParentInfo env c).toList.map (·.structName)
          let fields := (getStructureFields env c).toList.filterMap fun f =>
            (getProjFnForField? env c f).bind fun p => (env.find? p).bind fun ci => (resultOf ci.type).getAppFn.constName?
          go seen (above ++ fields ++ rest)

/-- Data that nobody minds having twice or on a built type. -/
def harmless : List Name :=
  [`DecidableEq, `Decidable, `DecidablePred, `DecidableRel, `DecidableLT, `DecidableLE, `Fintype, `Unique, `Inhabited]

structure Carrier where
  cls : Name
  types : Array Expr

/-- What is wrong with the form of a statement. -/
def faults (type : Expr) : MetaM (Array String) := do
  let env ← getEnv
  let mut out := #[]
  if type.getUsedConstants.any (isTechnical env) then out := out.push "technical"
  let more ← forallTelescope type fun xs concl => do
    let mut out : Array String := #[]
    let mut carriers : Array Carrier := #[]
    let mut objects : Array Expr := #[]
    let mut hypotheses : Array Expr := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      if ← isProp d.type then
        hypotheses := hypotheses.push d.type
        let named := match d.type with
          | .app (.app (.const ``Iff _) p) q | .app (.app (.app (.const ``Eq _) (.sort .zero)) p) q => p.isFVar || q.isFVar
          | _ => false
        if named then out := out.push "named proposition"
      else if d.binderInfo.isInstImplicit then
        let some (cls, types) ← forallTelescope d.type fun _ b => do
            let some c := b.getAppFn.constName? | return none
            return some (c, ← b.getAppArgs.filterM fun a => return (← whnfR (← inferType a)).isSort) | continue
        if harmless.contains cls || types.isEmpty then continue
        let isVariable (t : Expr) := t.getAppFn.isFVar
        if types.any (fun t => !isVariable t && !t.isConst) || !(isVariable types.back!) then out := out.push "structure on a built type"
        carriers := carriers.push { cls, types }
      else unless ← isTypeFamily d.type do objects := objects.push x
    -- Two sources for the same operation, order or topology.
    let mut twice := false
    for h : i in [0:carriers.size] do
      for h' : j in [i+1:carriers.size] do
        let (a, b) := (carriers[i], carriers[j])
        if a.types == b.types then
          let left := carried env a.cls
          if (carried env b.cls).toList.any left.contains then twice := true
    if twice then out := out.push "two structures on one type"
    -- An object that is not in the conclusion and that a single hypothesis mentions.
    let mut seen : Std.HashSet FVarId := {}
    let mut todo := (collectFVars {} concl).fvarIds.toList
    while true do
      let f :: rest := todo | break
      todo := rest
      if seen.contains f then continue
      seen := seen.insert f
      todo := (collectFVars {} (← f.getType)).fvarIds.toList ++ todo
    if objects.any fun x => !seen.contains x.fvarId! && (hypotheses.filter (·.containsFVar x.fvarId!)).size ≤ 1 then
      out := out.push "loose end"
    return out
  let mut all := #[]
  for f in out ++ more do unless all.contains f do all := all.push f
  return all

/-- `ok`, `long`, or what is wrong. -/
def formOf (type : Expr) : MetaM String := do
  if type.sizeWithoutSharing > short then return "long"
  let found ← limited 20000 #["no answer"] (faults type)
  return if found.isEmpty then "ok" else "|".intercalate found.toList

/-! ### Drawing without comparing -/

structure Drawn where
  fact : Fact
  row : String
  deriving Inhabited

/-- One draw from the first parent `a`. The second one comes from `libs`, each with the same chance. -/
def drawPlain (libs : Array Index) (a : Fact) (level : Nat) (id : String) (g : IO.Ref StdGen) : MetaM (String × Option Drawn) := do
  let crossed ← coin g
  let rewriting ← coin g
  let some lib ← pick g libs | return ("no library", none)
  let (what, found) ← if rewriting then drawRewrite lib a crossed g else drawDischarge lib a crossed g
  let some (b, levels, type, proof) := found | return (what, none)
  let size := type.sizeWithoutSharing
  if size > largest then return ("too large", none)
  let fact : Fact := { id, levels, type, proof, area := a.area, parents := a.parents ++ b.parents, level }
  let row := "\t".intercalate [id, if rewriting then "rewrite" else "discharge", a.area.toString, b.area.toString, toString size, toString type.hash,
    ← formOf type, "|".intercalate a.parents.toList, "|".intercalate b.parents.toList]
  return ("made", some { fact, row })

/-- `draws` draws. Writes `<name>.olean` with statements and proofs, `<name>.counts` with what became of the draws and `<name>.tsv` with a row for
each seed. Gives the number of seeds, or nothing if the shard was there or the time was up. -/
def shardPlain (libs : Array Index) (first : IO.Ref StdGen → MetaM Fact) (level draws deadline : Nat) (out name : String) (number : Nat) :
    MetaM (Option Nat) := do
  if ← System.FilePath.pathExists s!"{out}/{name}.tsv" then return none
  let start ← IO.monoMsNow
  let g ← IO.mkRef (mkStdGen (number * 1000003))
  let mut all : Array Drawn := #[]
  let mut counts : Std.HashMap String Nat := {}
  for k in [0:draws] do
    if (← IO.monoMsNow) > deadline then return none
    let run := do drawPlain libs (← first g) level s!"Seed.{name}.{level}.{k}" g
    let (what, made) ← limited 200000 ("failed", none) (withoutModifyingState run)
    if let some m := made then all := all.push m
    counts := counts.insert what (counts.getD what 0 + 1)
  saveFacts s!"{out}/{name}.olean" (all.map (·.fact))
  counts := counts.insert "ms" ((← IO.monoMsNow) - start)
  IO.FS.writeFile s!"{out}/{name}.counts" (String.join ((counts.toList.mergeSort (·.1 ≤ ·.1)).map fun (k, n) => s!"{k}\t{n}\n"))
  -- Last, since it marks the shard as done.
  IO.FS.writeFile s!"{out}/{name}.tsv" (String.join (all.map (·.row ++ "\n")).toList)
  return some all.size

/-! ### Slow checks -/

/-- An index by the coarse shape of the conclusion. -/
def coarseIndex (threads : Nat) (facts : Array Fact) : CoreM Index := do
  let keys := (← inParallel threads ((facts.size + chunk - 1) / chunk) fun i =>
    (facts.extract (i * chunk) ((i + 1) * chunk)).mapM fun f => limited 20000 {} do
      let k ← DiscrTree.mkPath (← coarse (← flex f).concl)
      return ({ concl := if isOpenKey k then none else some k } : Keys)).flatten
  let mut ix : Index := {}
  for h : i in [0:facts.size] do ix := ix.add facts[i] keys[i]!
  return ix

/-- The theorem of a coarse index that proves `type` in one step, if there is one. -/
def coarseStep (ix : Index) (type : Expr) : MetaM (Option String) :=
  forallTelescope type fun _ goal => do
    for i in ← ix.concl.getMatch (← coarse goal) do
      if ← limited 5000 false (proves ix.facts[i]! goal) then return some ix.facts[i]!.id
    return none

/-- The statement after `simp` has seen each hypothesis and the conclusion. Nothing if that settles it. -/
def simplified (ctx : Simp.Context) (procs : Simp.SimprocsArray) (type : Expr) : MetaM (Option Expr) :=
  forallTelescope type fun xs concl => do
    let simplify (e : Expr) : MetaM Expr := limited 5000 e do return (← simp e ctx procs).1.expr
    let concl ← simplify concl
    if concl.isTrue then return none
    let mut kept := #[]
    let mut hyps := #[]
    for x in xs do
      let t ← inferType x
      kept := kept.push x
      if (← isProp t) && (← isClass? t).isNone then
        let t ← simplify t
        if t.isFalse then return none
        unless t.isTrue do hyps := hyps.push t
    let body := hyps.foldr (fun h b => mkForall `h .default h b) concl
    some <$> mkForallFVars kept body (usedOnly := true)

/-! ### Printing -/

/-- A statement with neutral names for its variables, so that they do not say where it comes from. -/
def printed (type : Expr) : MetaM String :=
  withOptions (fun o => o.setBool `pp.proofs false) do
    forallTelescope type fun xs concl => do
      let mut lctx ← getLCtx
      let mut (types, objects, hyps) := (0, 0, 0)
      for x in xs do
        let d ← x.fvarId!.getDecl
        if d.binderInfo.isInstImplicit then continue
        else if ← isProp d.type then
          hyps := hyps + 1
          lctx := lctx.setUserName d.fvarId (.mkSimple s!"h{hyps}")
        else if ← isTypeFamily d.type then
          lctx := lctx.setUserName d.fvarId (.mkSimple (String.singleton (Char.ofNat (65 + types % 26)) ++ if types < 26 then "" else "'"))
          types := types + 1
        else
          objects := objects + 1
          lctx := lctx.setUserName d.fvarId (.mkSimple s!"x{objects}")
      withLCtx lctx (← getLocalInstances) do
        let mut parts := #[]
        for x in xs do
          let d ← x.fvarId!.getDecl
          let t ← ppExpr d.type
          parts := parts.push (if d.binderInfo.isInstImplicit then s!"[{t}]" else s!"({d.userName} : {t})")
        return s!"{" ".intercalate parts.toList}\n  ⊢ {← ppExpr concl}"

/-- The chosen seeds, from the compiled files in a folder. -/
def readSeeds (folder : System.FilePath) (wanted : Std.HashSet String) : IO (Std.HashMap String Fact) := do
  let mut found := {}
  for entry in ← System.FilePath.readDir folder do
    unless entry.path.extension == some "olean" do continue
    for ci in (← readModuleData entry.path).1.constants do
      if let .thmInfo v := ci then
        if wanted.contains v.name.toString then
          found := found.insert v.name.toString
            { id := v.name.toString, levels := v.levelParams, type := v.type, proof := v.value, area := .anonymous, parents := #[], level := 0 }
  return found

end Consilean.Seeds
