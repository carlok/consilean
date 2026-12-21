import Mathlib

/-!
Statements that `to_dual` made in Sprint 14 from theorems without a counterpart, for Sprint 15. Reads
`theorem<TAB>name of its dual` from `CONSILEAN_NAMES` and the duals from the `.olean` named by `CONSILEAN_MADE`.
Writes `theorem<TAB>verdict<TAB>detail<TAB>statement` to `CONSILEAN_OUT`. The verdict is

* `itself`: the theorem and its dual give each other,
* `known`: so do the dual and another theorem, named in the detail,
* `new`: no theorem that speaks of the same constants does.

`≥` and `>` count as `≤` and `<`.
-/

open Lean Meta

/-- Whether a statement follows by applying another one to its variables and hypotheses. As in `UseLinks.lean`, for types. -/
partial def gives (a b : ConstantInfo) : MetaM Bool := withTransparency .instances do
  let levels ← a.levelParams.mapM fun _ => mkFreshLevelMVar
  withLocalDeclD `h (a.type.instantiateLevelParams a.levelParams levels) fun h => do
  forallTelescope b.type fun xs goal => do
    let mut type ← inferType h
    let mut holes := #[]
    while type.isForall do
      let hole ← mkFreshExprMVar (type.bindingDomain!.instantiateRev holes)
      holes := holes.push hole
      type := type.bindingBody!
    unless ← isDefEq (type.instantiateRev holes) goal do return false
    let (proofs, others) ← holes.toList.partitionM fun h => do isProp (← inferType h)
    unless ← fill xs (proofs ++ others) do return false
    let proof ← instantiateMVars (mkAppN h holes)
    unless !proof.hasExprMVar && (← isTypeCorrect proof) do return false
    isDefEq (← inferType proof) goal
where
  fill (xs : Array Expr) : List Expr → MetaM Bool
    | [] => return true
    | h :: rest => do
      if !(← instantiateMVars h).isMVar then return ← fill xs rest
      let saved ← saveState
      for x in xs do
        if (← isDefEq (← inferType h) (← inferType x)) && (← isDefEq h x) then
          if ← fill xs rest then return true
        saved.restore
      return false

def same (a b : ConstantInfo) : MetaM Bool := do
  try return (← withoutModifyingState (gives a b)) && (← withoutModifyingState (gives b a)) catch _ => return false

/-- The constants of a statement, without order or repetition. Theorems and instances are left out. In a statement theorems
stand inside proofs, such as the proof in `⟨min a x, min_le_left a x⟩`, and instances can reach the same class by another
path, such as `SemilatticeSup.toPartialOrder` for `SemilatticeInf.toPartialOrder`. Two statements can differ there and
still be the same. -/
def speaksOf (leftOut : Name → Bool) (type : Expr) : UInt64 :=
  let names := type.getUsedConstants.filter (!leftOut ·) |>.map fun n => if n == ``GE.ge then ``LE.le else if n == ``GT.gt then ``LT.lt else n
  let names := names.foldl (init := ({} : NameSet)) (·.insert ·)
  names.foldl (init := 7) fun h n => mixHash h (hash n)

set_option maxHeartbeats 0 in
run_meta do
  let some list ← IO.getEnv "CONSILEAN_NAMES" | throwError "CONSILEAN_NAMES is not set"
  let some made ← IO.getEnv "CONSILEAN_MADE" | throwError "CONSILEAN_MADE is not set"
  let some out ← IO.getEnv "CONSILEAN_OUT" | throwError "CONSILEAN_OUT is not set"
  let (data, _) ← readModuleData made
  let duals := data.constants.foldl (init := (∅ : Std.HashMap String ConstantInfo)) fun m ci => m.insert ci.name.toString ci
  let wanted := (← IO.FS.lines list).map (·.splitOn "\t") |>.filter (·.length == 2)
  let texts := wanted.foldl (init := (∅ : Std.HashSet String)) fun s row => s.insert row[0]!
  let env ← getEnv
  let leftOut := fun n => match env.find? n with
    | some (.thmInfo _) => true
    | some _ => isInstanceCore env n
    | none => (duals[n.toString]?.map (· matches .thmInfo _)).getD false
  let speaksOf := speaksOf leftOut
  let mut sources : Std.HashMap String ConstantInfo := ∅
  let mut near : Std.HashMap UInt64 (Array ConstantInfo) := ∅
  for row in wanted do
    if let some ci := duals[row[1]!]? then near := near.insert (speaksOf ci.type) #[]
  for (n, ci) in env.constants.map₁ do
    unless ci matches .thmInfo _ do continue
    let key := speaksOf ci.type
    if let some found := near[key]? then near := near.insert key (found.push ci)
    let text := n.toString
    if texts.contains text then sources := sources.insert text ci
  let mut lines := #[]
  for row in wanted do
    let some source := sources[row[0]!]? | throwError "unknown theorem {row[0]!}"
    let some dual := duals[row[1]!]? | throwError "unknown dual {row[1]!}"
    let mut verdict := ("new", "")
    if ← same source dual then verdict := ("itself", "")
    else
      for other in ((near[speaksOf dual.type]?).getD #[]).qsort (fun a b => a.name.toString < b.name.toString) do
        if ← same other dual then
          verdict := ("known", other.name.toString)
          break
    let text ← withOptions (fun o => (o.setBool `pp.funBinderTypes false).setBool `pp.universes false) do ppExpr dual.type
    let text := (text.pretty 1000000).map fun c => if c == '\n' || c == '\t' then ' ' else c
    lines := lines.push s!"{row[0]!}\t{verdict.1}\t{verdict.2}\t{text}"
  IO.FS.writeFile out ("\n".intercalate lines.toList ++ "\n")
