import Mathlib
import Seeds

/-!
Gate 2 of Sprint 16: hidden theorems of one step, rebuilt from the right parents. A theorem of Mathlib is planted
when its proof is `A … (B …) …` or `Iff.mp (B …) (A …)`, or the same with `Iff.mpr`, where every other proof is one of its own
hypotheses. Reads the names of the theorems from `CONSILEAN_NAMES`, and how many of each rule from
`CONSILEAN_COUNT`. Writes to `CONSILEAN_OUT` one line each: rule, theorem, A, B, rebuilt or not.
-/

open Lean Meta Consilean.Seeds

structure Planted where
  rule : String
  name : String
  a : String
  b : String
  deriving Inhabited

/-- The theorem at the head of a proof, if all proofs it is given are variables, apart from `leave`. -/
def headTheorem (known : Std.HashSet String) (e : Expr) (leave : Option Nat := none) : MetaM (Option String) := do
  let e := e.eta
  let .const n _ := e.getAppFn | return none
  unless known.contains n.toString do return none
  let args := e.getAppArgs
  for h : i in [0:args.size] do
    if some i == leave then continue
    if ← isProof args[i] then
      if (← isClass? (← inferType args[i])).isSome then continue
      unless args[i].eta.isFVar do return none
  return some n.toString

def shapeOf (known : Std.HashSet String) (name : String) (value : Expr) : MetaM (Option Planted) :=
  lambdaTelescope value fun _ body => do
    let args := body.getAppArgs
    if body.isAppOfArity ``Iff.mp 4 || body.isAppOfArity ``Iff.mpr 4 then
      let some b ← headTheorem known args[2]! | return none
      let some a ← headTheorem known args[3]! | return none
      return some { rule := "rewrite", name, a, b }
    let mut found : Option (Nat × String) := none
    for h : i in [0:args.size] do
      unless ← isProof args[i] do continue
      if (← isClass? (← inferType args[i])).isSome || args[i].eta.isFVar then continue
      let some b ← lambdaTelescope args[i] fun _ e => headTheorem known e | return none
      if found.isSome then return none
      found := some (i, b)
    let some (i, b) := found | return none
    let some a ← headTheorem known body (leave := some i) | return none
    return some { rule := "discharge", name, a, b }

def rebuild (facts : Std.HashMap String Fact) (p : Planted) : MetaM Bool := do
  let some a := facts[p.a]? | return false
  let some b := facts[p.b]? | return false
  let some t := facts[p.name]? | return false
  let works (s : Option Statement) : MetaM Bool := do
    let some (levels, type, proof) := s | return false
    let seed : Fact := { id := "", levels, type, proof, area := .anonymous, parents := #[], level := 1 }
    limited 20000 false <| forallTelescope t.type fun _ goal => proves seed goal
  if p.rule == "rewrite" then
    [false, true].anyM fun symm => do works (← limited 20000 none (rewriteWith a b symm))
  else
    let n ← forallTelescope a.type fun xs _ => return xs.size
    (List.range n).anyM fun i => [true, false].anyM fun fixA => do works (← limited 20000 none (dischargeWith a b i fixA))

set_option maxHeartbeats 0 in
run_meta do
  let get (n : String) : MetaM String := do
    let some v ← IO.getEnv n | throwError "{n} is not set"
    return v
  let count := (← get "CONSILEAN_COUNT").toNat!
  let threads := (← get "CONSILEAN_THREADS").toNat!
  let all ← readFacts (← get "CONSILEAN_NAMES")
  let known := Std.HashSet.ofArray (all.map (·.id))
  let facts : Std.HashMap String Fact := all.foldl (fun m f => m.insert f.id f) {}
  -- In random order, until there are enough of each rule.
  let mut order := all.filter fun f => !f.area.isAnonymous
  let mut g := mkStdGen 0
  for i in [0:order.size] do
    let (j, g') := randNat g i (order.size - 1)
    g := g'
    order := order.swapIfInBounds i j
  let env ← getEnv
  let mut planted : Array Planted := #[]
  for f in order do
    if (["rewrite", "discharge"].all fun r => (planted.filter (·.rule == r)).size ≥ count) then break
    unless (env.getModuleIdxFor? f.id.toName).any (fun i => env.header.moduleNames[i.toNat]!.getRoot == `Mathlib) do continue
    let some value := (env.find? f.id.toName).bind (·.value? (allowOpaque := true)) | continue
    let some p ← limited 20000 none (withoutModifyingState (shapeOf known f.id value)) | continue
    if (planted.filter (·.rule == p.rule)).size < count then planted := planted.push p
  let planted' := planted
  let results ← inParallel threads planted'.size fun i => withoutModifyingState (rebuild facts planted'[i]!)
  IO.FS.writeFile (← get "CONSILEAN_OUT") <| String.join <| (planted'.zip results).toList.map fun (p, ok) =>
    s!"{p.rule}\t{p.name}\t{p.a}\t{p.b}\t{if ok then "rebuilt" else "missed"}\n"
