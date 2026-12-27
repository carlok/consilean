import Search

/-!
Sprint 22: pairs of theorems that meet at a rare notion which is gone from the result. The rule is rule 1 of `Seeds.lean`: `b` proves a hypothesis
of `a`. The notion is the head of that hypothesis. Nothing is drawn, every pair is tried. The checks of form are those of `Search.lean`.
The drivers are `JointPilots.lean`, `JointMake.lean`, `JointSift.lean`, `JointGather.lean`, `JointPrint.lean` and `JointDocs.lean`.
-/

open Lean Meta

namespace Consilean.Seeds

/-- A notion is rare if fewer theorems than this mention it. -/
def rare : Nat := 300

/-- `IsClosed` for `∀ i, IsClosed (s i)`. -/
def headOf (e : Expr) : Option Name := (resultOf e).getAppFn.constName?

structure Notions where
  /-- How many theorems mention a constant in their statement. -/
  mentions : Std.HashMap Name Nat := {}
  /-- The heads of conclusions. -/
  concluded : NameSet := {}

def Notions.of (facts : Array Fact) : Notions := Id.run do
  let mut mentions := {}
  let mut concluded := {}
  for f in facts do
    for c in f.type.getUsedConstants do mentions := mentions.insert c (mentions.getD c 0 + 1)
    if let some c := headOf f.type then concluded := concluded.insert c
  return { mentions, concluded }

def Notions.isRare (ns : Notions) (env : Environment) (c : Name) : Bool :=
  ns.mentions.getD c 0 < rare && ns.concluded.contains c && !isClass env c

/-- The hypotheses of a statement about a rare notion, by their place. -/
def Notions.hypotheses (ns : Notions) (env : Environment) (type : Expr) : Array (Nat × Name) := go type 0 #[]
where
  go : Expr → Nat → Array (Nat × Name) → Array (Nat × Name)
    | .forallE _ d b bi, i, out => go b (i + 1) <| match headOf d with
      | some c => if !bi.isInstImplicit && ns.isRare env c then out.push (i, c) else out
      | none => out
    | _, _, out => out

/-- `b` is to prove hypothesis `place` of `a`. All of `notions` have to be gone from the result. -/
structure Pair where
  a : Fact
  b : Fact
  place : Nat
  notions : Array Name
  deriving Inhabited

/-- The theorems of the library that may prove hypothesis `i` of `a`, by the index. -/
def suppliers (lib : Index) (a : Fact) (i : Nat) (notions : Array Name) : MetaM (Array Pair) := do
  let found ← limited 20000 #[] (dischargers lib a i)
  return found.filterMap fun j => let b := lib.facts[j]!; if isPartner b a false then some { a, b, place := i, notions } else none

/-- The results of a pair. Types and instances of `a` stay fixed, or those of `b`, and both are tried. -/
def Pair.results (p : Pair) : MetaM (Array Statement) := do
  let mut out := #[]
  for side in [true, false] do
    if let some s ← limited 20000 none (withoutModifyingState (dischargeWith p.a p.b p.place side)) then
      unless out.any (·.2.1 == s.2.1) do out := out.push s
  return out

def Pair.row (p : Pair) (ns : Notions) (id : String) (type : Expr) : MetaM (String × String) := do
  let used := type.getUsedConstants
  let form ← if p.notions.any used.contains then pure "notion stays" else formFrom p.a p.b none type
  let several (xs : Array String) := "|".intercalate xs.toList
  return (form, "\t".intercalate [id, "discharge", p.a.area.toString, p.b.area.toString, toString type.sizeWithoutSharing, toString type.hash, form,
    several p.a.parents, several p.b.parents, several (p.notions.map toString), several (p.notions.map fun c => toString (ns.mentions.getD c 0))])

/-- Tries every pair of the jobs. Writes `<name>.olean`, `<name>.counts` and `<name>.tsv` as `shardPlain` does. The rows also have the notions and how
many theorems mention them. Above level 1 the compiled file has only the seeds of good form, to save space, and the rows have all. `tried` counts the pairs of all shards, and no shard starts once there are `most`. -/
def shardJoint (ns : Notions) (jobs : Array (MetaM (Array Pair))) (level deadline most : Nat) (tried : IO.Ref Nat) (out name : String) : MetaM (Option Nat) := do
  if ← System.FilePath.pathExists s!"{out}/{name}.tsv" then return none
  if (← tried.get) ≥ most then return none
  let start ← IO.monoMsNow
  let mut facts : Array Fact := #[]
  let mut rows : Array String := #[]
  let mut counts : Std.HashMap String Nat := {}
  for job in jobs do
    let pairs ← withoutModifyingState job
    tried.modify (· + pairs.size)
    counts := counts.insert "pairs" (counts.getD "pairs" 0 + pairs.size)
    for p in pairs do
      if (← IO.monoMsNow) > deadline then return none
      let results ← p.results
      if results.isEmpty then counts := counts.insert "does not fit" (counts.getD "does not fit" 0 + 1)
      for (levels, type, proof) in results do
        if type.sizeWithoutSharing > largest then
          counts := counts.insert "too large" (counts.getD "too large" 0 + 1)
          continue
        let id := s!"Seed.{name}.{level}.{rows.size}"
        let (form, row) ← limited 200000 ("no answer", "") (withoutModifyingState (p.row ns id type))
        rows := rows.push row
        if level == 1 || form == "ok" then facts := facts.push { id, levels, type, proof, area := p.a.area, parents := p.a.parents ++ p.b.parents, level }
  counts := counts.insert "made" rows.size
  saveFacts s!"{out}/{name}.olean" facts
  counts := counts.insert "ms" ((← IO.monoMsNow) - start)
  IO.FS.writeFile s!"{out}/{name}.counts" (String.join ((counts.toList.mergeSort (·.1 ≤ ·.1)).map fun (k, n) => s!"{k}\t{n}\n"))
  -- Last, since it marks the shard as done.
  IO.FS.writeFile s!"{out}/{name}.tsv" (String.join ((rows.filter (· != "")).map (· ++ "\n")).toList)
  return some rows.size

/-- As `printed`, for reading: bound variables come with their types, and an instance has a name if the statement mentions it by name. -/
def printedInFull (type : Expr) : MetaM String :=
  withOptions (fun o => (o.setBool `pp.proofs false).setBool `pp.funBinderTypes true) do
    forallTelescope type fun xs concl => do
      let mut lctx ← getLCtx
      let mut (types, objects, hyps, insts) := (0, 0, 0, 0)
      for x in xs do
        let d ← x.fvarId!.getDecl
        if d.binderInfo.isInstImplicit then
          insts := insts + 1
          lctx := lctx.setUserName d.fvarId (.mkSimple s!"inst{insts}")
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
        let goal := toString (← ppExpr concl)
        let mut shown : Array (Bool × String × String) := #[]
        for x in xs do
          let d ← x.fvarId!.getDecl
          shown := shown.push (d.binderInfo.isInstImplicit, toString d.userName, toString (← ppExpr d.type))
        let everything := goal ++ String.join (shown.map (·.2.2)).toList
        let parts := shown.map fun (inst, name, t) =>
          if !inst then s!"({name} : {t})" else if (everything.splitOn name).length > 1 then s!"[{name} : {t}]" else s!"[{t}]"
        return s!"{" ".intercalate parts.toList}\n  ⊢ {goal}"

end Consilean.Seeds
