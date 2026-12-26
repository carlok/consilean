import Holes
import Seeds

/-!
Sprint 20: seeds of level 1 drawn in two ways and compared at once with the later theorems. The rules, the index, the
filters and the one-step test are those of `Seeds.lean`. Only the order differs. There every seed goes through the filters and
is compared afterwards. Here it is compared first, and the slow filters see only the few that prove something.
The drivers are `SeedsSteer.lean` and `SeedsControl.lean`.
-/

open Lean Meta

namespace Consilean.Seeds

/-- The later theorems, found by their conclusion. -/
structure Later where
  facts : Array (Name × Expr) := #[]
  goals : DiscrTree Nat := {}
  deriving Inhabited

/-- `e` with every argument from depth `n` on left open. -/
partial def blur (n : Nat) (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if e.getAppFn.isMVar || e.getAppNumArgs == 0 then return e
  let args ← e.getAppArgs.mapM fun x => do
    if n == 0 || (← whnfR (← inferType x)).isForall then mkFreshExprMVar (← inferType x) else blur (n - 1) x
  return mkAppN e.getAppFn args

/-- Relations with very many theorems. Their sides are looked at, and of everything else only the name in front. -/
def relations : List Name := [``Eq, ``Iff, ``Ne, ``LE.le, ``LT.lt, ``Membership.mem, ``HasSubset.Subset, ``Not]

/-- The shape by which a conclusion is looked up. It is coarse on purpose. The one-step test unfolds definitions, and a table of exact
shapes would hide from it that `Continuous (f ∘ g)` is `Continuous fun x => f (g x)`. -/
def coarse (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  try
    let c ← blur (if e.getAppFn.constName?.any relations.contains then 1 else 0) e
    -- A value that is applied to more arguments than its name takes cannot be left open.
    discard <| DiscrTree.mkPath c
    return c
  catch _ => return e

def readable (env : Environment) (type : Expr) : MetaM Bool := do
  if (Consilean.Holes.missing? env type).isSome then return false
  limited 200000 false do
    check type
    isProp type

def readLater (threads : Nat) (path : System.FilePath) : CoreM Later := do
  let env ← getEnv
  let statements ← Consilean.Holes.readStatements path
  let keys ← inParallel threads statements.size fun i => do
    let type := statements[i]!.2.2
    unless ← readable env type do return none
    some <$> forallTelescope type fun _ goal => do DiscrTree.mkPath (← coarse goal)
  let mut later : Later := {}
  for (n, _, type) in statements, k in keys do
    let some k := k | continue
    later := { facts := later.facts.push (n, type), goals := later.goals.insertKeyValue k later.facts.size }
  return later

/-- The later theorems that `f` proves in one step. As in `Index.allSteps`, seen from the other side. -/
def Later.provedBy (later : Later) (f : Fact) : MetaM (Array Nat) := withoutModifyingState do
  let o ← flex f
  if isOpenKey (← DiscrTree.mkPath o.concl) then return #[]
  (← later.goals.getUnify (← coarse o.concl)).filterM fun i =>
    forallTelescope later.facts[i]!.2 fun _ goal => limited 5000 false (proves f goal)

/-- First parents with their weights, added up. -/
structure Urn where
  facts : Array Fact
  /-- `sums[i]` is the weight of the facts before `i`. -/
  sums : Array Nat
  total : Nat
  deriving Inhabited

def Urn.of (facts : Array Fact) (weight : Fact → Nat) : Urn := Id.run do
  let mut sums := #[]
  let mut total := 0
  for f in facts do
    sums := sums.push total
    total := total + weight f
  return { facts, sums, total }

/-- The last `i` with `sums[i] ≤ x`. -/
def Urn.find (u : Urn) (x : Nat) : Nat := Id.run do
  let mut low := 0
  let mut high := u.sums.size
  while low + 1 < high do
    let middle := (low + high) / 2
    if u.sums[middle]! ≤ x then low := middle else high := middle
  return low

def Urn.pick (u : Urn) (g : IO.Ref StdGen) : MetaM Fact := do
  let x ← g.modifyGet fun s => randNat s 0 (u.total - 1)
  return u.facts[u.find x]!

structure Hit where
  fact : Fact
  later : Name
  rule : String
  /-- Why it does not count, or `hit`. -/
  state : String
  deriving Inhabited

/-- Why a seed that proves the later theorem `i` does not count, or `hit`. -/
def judge (lib : Index) (later : Later) (simpCtx : Simp.Context) (procs : Simp.SimprocsArray) (f : Fact) (i : Nat) : MetaM String := do
  if let some why ← dropped lib simpCtx procs f.type then return why
  if let some _ ← lib.oneStep later.facts[i]!.2 then return "later theorem in one step"
  return "hit"

/-- Milliseconds spent on making, comparing and filtering. -/
abbrev Clock := IO.Ref (Array Nat)

def timed {α : Type} (clock : Clock) (k : Nat) (x : MetaM α) : MetaM α := do
  let start ← IO.monoMsNow
  let a ← x
  let stop ← IO.monoMsNow
  clock.modify fun c => c.modify k (· + (stop - start))
  return a

/-- One draw from the first parent `a`, with the same choices in the same order as `draw`. -/
def drawAgainst (lib : Index) (later : Later) (simpCtx : Simp.Context) (procs : Simp.SimprocsArray) (a : Fact) (id : String)
    (g : IO.Ref StdGen) (clock : Clock) : MetaM (String × Array Hit) := do
  let crossed ← coin g
  let rewriting ← coin g
  let (what, found) ← timed clock 0 <| if rewriting then drawRewrite lib a crossed g else drawDischarge lib a crossed g
  let some (b, levels, type, proof) := found | return (what, #[])
  if type.sizeWithoutSharing > largest then return ("too large", #[])
  let fact : Fact := { id, levels, type, proof, area := a.area, parents := a.parents ++ b.parents, level := 1 }
  let proved ← timed clock 1 <| later.provedBy fact
  let hits ← timed clock 2 <| proved.mapM fun i => do
    let state ← judge lib later simpCtx procs fact i
    return { fact, later := later.facts[i]!.1, rule := if rewriting then "rewrite" else "discharge", state }
  return ("made", hits)

/-- `draws` draws. Writes `<name>.tsv` with a row for each later theorem that a seed proves, `<name>.olean` with those seeds,
and `<name>.counts` with what became of the draws. Gives the number of seeds made, or nothing if the shard was there or the time was up. -/
def shardAgainst (lib : Index) (later : Later) (first : IO.Ref StdGen → MetaM Fact) (draws deadline : Nat) (out name : String) (number : Nat) :
    MetaM (Option Nat) := do
  if ← System.FilePath.pathExists s!"{out}/{name}.tsv" then return none
  let (simpCtx, procs) ← simpSetup
  let g ← IO.mkRef (mkStdGen (number * 1000003))
  let clock ← IO.mkRef #[0, 0, 0]
  let mut hits : Array Hit := #[]
  let mut counts : Std.HashMap String Nat := {}
  for k in [0:draws] do
    if (← IO.monoMsNow) > deadline then return none
    let run := do drawAgainst lib later simpCtx procs (← first g) s!"Seed.{name}.1.{k}" g clock
    let (what, proved) ← limited 200000 ("failed", #[]) (withoutModifyingState run)
    hits := hits ++ proved
    counts := counts.insert what (counts.getD what 0 + 1)
  let mut facts : Array Fact := #[]
  for h in hits do unless facts.any (·.id == h.fact.id) do facts := facts.push h.fact
  saveFacts s!"{out}/{name}.olean" facts
  let spent := (← clock.get).zip #["ms making", "ms comparing", "ms filtering"] |>.toList.map fun (n, k) => (k, n)
  IO.FS.writeFile s!"{out}/{name}.counts" (String.join ((counts.toList.mergeSort (·.1 ≤ ·.1) ++ spent).map fun (k, n) => s!"{k}\t{n}\n"))
  -- Last, since it marks the shard as done.
  IO.FS.writeFile s!"{out}/{name}.tsv" (String.join (hits.map fun h =>
    "\t".intercalate [h.fact.id, h.state, h.rule, toString h.fact.type.sizeWithoutSharing, "|".intercalate h.fact.parents.toList, h.later.toString] ++ "\n").toList)
  return some (counts.getD "made" 0)

end Consilean.Seeds
