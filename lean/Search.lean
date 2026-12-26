import Sound

/-!
Sprint 21: a search for theorems that nobody has stated. The rules and the index are those of `Seeds.lean`, and the
one-step test is that of `Sound.lean`.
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

/-- Is a theorem in front of the name? Then it belongs to the inside of that proof. -/
def insideProof (env : Environment) : Name → Bool
  | .str p _ | .num p _ => (env.find? p matches some (.thmInfo _)) || insideProof env p
  | .anonymous => false

def isTechnical (env : Environment) (n : Name) : Bool :=
  [``Nat.ble, ``Nat.blt, ``PLift, ``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize].contains n || n.components.contains `Internal || insideProof env n ||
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

/-- A variable in front that the rest does not depend on. -/
def idleBinder : Expr → Bool
  | .forallE _ _ b _ => !b.hasLooseBVar 0 || idleBinder b
  | _ => false

/-- Does a term use a structure that is not the one Lean finds there by itself? A reader of the statement cannot see that. -/
def hiddenStructure (e : Expr) : MetaM Bool := do
  let mut seen : Std.HashSet Expr := {}
  let mut todo := [e]
  while true do
    let t :: rest := todo | break
    todo := rest
    if seen.contains t then continue
    seen := seen.insert t
    match t with
    | .app .. =>
      let f := t.getAppFn
      let args := t.getAppArgs
      let infos : Array ParamInfo ← if f.hasLooseBVars then pure #[] else do
        let info ← getFunInfoNArgs f args.size
        pure info.paramInfo
      for h : i in [0:args.size] do
        let a := args[i]
        if (infos[i]?.any (·.isInstImplicit)) then
          if a.hasLooseBVars then continue
          let type ← inferType a
          let some cls ← isClass? type | continue
          unless isDataClass (← getEnv) cls do continue
          let some found ← synthInstance? type | return true
          unless ← withReducibleAndInstances (isDefEq found a) do
            unless ← withTransparency .default (isDefEq found a) do return true
        else todo := a :: todo
      todo := f :: todo
    | .lam _ d b _ | .forallE _ d b _ => todo := d :: b :: todo
    | .mdata _ b => todo := b :: todo
    | _ => pure ()
  return false

structure Carrier where
  cls : Name
  types : Array Expr

/-- What is wrong with the form of a statement. -/
def faults (type : Expr) : MetaM (Array String) := do
  let env ← getEnv
  let mut out := #[]
  if type.getUsedConstants.any (isTechnical env) then out := out.push "technical"
  if type.getForallBody matches .app (.app (.const ``Iff _) (.app (.const ``Not _) _)) (.app (.const ``Not _) _) then
    out := out.push "both sides negated"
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
        if let .app (.app (.app (.const ``Eq _) _) p) q := d.type then
          if p.isFVar && q.isFVar then out := out.push "two names for one object"
      else if d.binderInfo.isInstImplicit then
        if idleBinder d.type then out := out.push "structure on a built type"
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
    if out.isEmpty then
      if ← hiddenStructure concl then out := out.push "hidden structure"
    return out
  let mut all := #[]
  for f in out ++ more do unless all.contains f do all := all.push f
  return all

/-- `ok`, `long`, or what is wrong. -/
def formOf (type : Expr) : MetaM String := do
  if type.sizeWithoutSharing > short then return "long"
  let found ← limited 20000 #["no answer"] (faults type)
  return if found.isEmpty then "ok" else "|".intercalate found.toList

/-! ### Faults that the parents show -/

/-- An object, and no type, proof or structure. -/
def isObject (x : Expr) : MetaM Bool := do
  let d ← x.fvarId!.getDecl
  return !d.binderInfo.isInstImplicit && !(← isProp d.type) && !(← isTypeFamily d.type)

/-- What makes rewriting with `b` a disguise. `symm` is the direction from right to left. -/
def disguise (b : Fact) (symm : Bool) : MetaM (Option String) := forallTelescope b.type fun xs concl => do
  if ← xs.allM fun x => do return (← inferType x).isProp || (← isProof x) then return some "logic"
  let some (l, r) := sidesOf concl | return none
  if ← limited 2000 false (withTransparency .default (isDefEq l r)) then return some "definition"
  -- The side that disappears, and the one that takes its place.
  let (old, new) := if symm then (r, l) else (l, r)
  let objects ← xs.filterM isObject
  let within (e : Expr) := objects.filter fun x => e.containsFVar x.fvarId!
  let added := (within new).filter fun x => !(within old).contains x
  if added.isEmpty then return none
  if (within old).isEmpty then return some "invented object"
  let hypotheses ← xs.filterMapM fun x => do
    let t ← inferType x
    return if (← isProp t) && (← isClass? t).isNone then some t else none
  return if added.any fun x => !hypotheses.any (·.containsFVar x.fvarId!) then some "invented object" else none

/-- As `drawRewrite` in `Seeds.lean`, with the same choices, but it also gives the direction. -/
def drawRewriteWith (ix : Index) (a : Fact) (crossed : Bool) (g : IO.Ref StdGen) : MetaM (String × Option (Fact × Statement × Bool)) := do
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
      if let some s ← limited 20000 none (rewriteAt a ix.facts[j]! symm k side) then return ("made", some (ix.facts[j]!, s, symm))
  return ("does not fit", none)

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

/-- The form of a seed, once more with its parents in view. `direction` is that of a rewrite. -/
def formFrom (a b : Fact) (direction : Option Bool) (type : Expr) : MetaM String := do
  let form ← formOf type
  if form != "ok" then return form
  let env ← getEnv
  if [a, b].any fun f => isTechnical env f.id.toName then return "technical"
  if let some symm := direction then
    if let some why ← limited 20000 (some "no answer") (disguise b symm) then return why
  limited 20000 "no answer" do
    let text ← printed type
    return if text == (← printed a.type) || text == (← printed b.type) then "reads like a parent" else "ok"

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
  let (what, found) ← if rewriting then drawRewriteWith lib a crossed g else do
    let (what, found) ← drawDischarge lib a crossed g
    pure (what, found.map fun (b, s) => (b, s, false))
  let some (b, (levels, type, proof), symm) := found | return (what, none)
  let size := type.sizeWithoutSharing
  if size > largest then return ("too large", none)
  let fact : Fact := { id, levels, type, proof, area := a.area, parents := a.parents ++ b.parents, level }
  let row := "\t".intercalate [id, if rewriting then "rewrite" else "discharge", a.area.toString, b.area.toString, toString size, toString type.hash,
    ← formFrom a b (if rewriting then some symm else none) type, "|".intercalate a.parents.toList, "|".intercalate b.parents.toList]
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

/-- The statement after `simp` has seen each hypothesis and the conclusion. Nothing if that settles it. -/
def simplified (ctx : Simp.Context) (procs : Simp.SimprocsArray) (type : Expr) : MetaM (Option Expr) :=
  forallTelescope type fun xs concl => do
    let simplify (e : Expr) : MetaM Expr := limited 5000 e do return (← simp e ctx procs).1.expr
    let concl ← simplify concl
    if concl.isTrue then return none
    let mut hyps := #[]
    let mut stated : FVarIdSet := {}
    for x in xs do
      let t ← inferType x
      if (← isProp t) && (← isClass? t).isNone then
        stated := stated.insert x.fvarId!
        let t ← simplify t
        if t.isFalse then return none
        unless t.isTrue do hyps := hyps.push t
    let body := hyps.foldr (fun h b => mkForall `h .default h b) concl
    -- An old hypothesis stays only if something mentions its proof. Everything else stays, since a proof may need a structure that
    -- the statement does not mention.
    let mut out := body
    for x in xs.reverse do
      if !stated.contains x.fvarId! || out.containsFVar x.fvarId! then out ← mkForallFVars #[x] out
    return some out

/-- A statement with its two sides exchanged, if it has any. -/
def turned (type : Expr) : MetaM (Option Expr) := forallTelescope type fun xs concl => do
  let some (l, r) := sidesOf concl | return none
  let back ← if concl.isAppOf ``Iff then pure (mkIff r l) else mkEq r l
  some <$> mkForallFVars xs back

/-- The theorem that proves `type` in one step, read from either side. -/
def coarseEither (env : Environment) (ix : Index) (type : Expr) : MetaM (Option String) := do
  if let some n ← coarseStep env ix type then return some n
  let some back ← turned type | return none
  coarseStep env ix back

/-- A hypothesis that always holds, or never, given the ones before it, by one theorem or by `simp`. -/
def idleHypothesis (env : Environment) (ix : Index) (ctx : Simp.Context) (procs : Simp.SimprocsArray) (type : Expr) : MetaM (Option String) := do
  let claims ← forallTelescope type fun xs _ => do
    let mut out := #[]
    for h : i in [0:xs.size] do
      let t ← inferType xs[i]
      if (← isProp t) && (← isClass? t).isNone then
        out := out.push ("always holds", ← mkForallFVars xs[0:i] t)
        out := out.push ("never holds", ← mkForallFVars xs[0:i] (mkNot t))
    return out
  for (what, claim) in claims do
    if (← bySimp ctx procs claim) || (← coarseEither env ix claim).isSome then return some what
  return none

/-! ### Reading saved seeds -/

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
