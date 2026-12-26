import Mathlib
import Steer

/-!
Does an older theorem prove a seed, or the later theorem that the seed proves, in one step? Asked again for the seeds that are left,
with the coarse table of `Steer.lean`, since the exact one has a blind spot. Reads pairs of a seed and a later theorem from
`CONSILEAN_PAIRS`, the seeds from the compiled files in the folder `CONSILEAN_SEEDS`, and the other files as `SeedsSteer.lean` does.
Writes to `CONSILEAN_OUT`: seed, later theorem, `hit` or why not, and the older theorem. Prints no name.
-/

open Lean Meta Consilean.Seeds

def coarseIndex (threads : Nat) (facts : Array Fact) : CoreM Index := do
  let keys := (← inParallel threads ((facts.size + chunk - 1) / chunk) fun i =>
    (facts.extract (i * chunk) ((i + 1) * chunk)).mapM fun f => limited 20000 {} do
      let k ← DiscrTree.mkPath (← coarse (← flex f).concl)
      return ({ concl := if isOpenKey k then none else some k } : Keys)).flatten
  let mut ix : Index := {}
  for h : i in [0:facts.size] do ix := ix.add facts[i] keys[i]!
  return ix

def coarseStep (ix : Index) (type : Expr) : MetaM (Option String) :=
  forallTelescope type fun _ goal => do
    for i in ← ix.concl.getMatch (← coarse goal) do
      if ← limited 5000 false (proves ix.facts[i]! goal) then return some ix.facts[i]!.id
    return none

set_option maxHeartbeats 0 in
run_meta do
  let get (n : String) : MetaM String := do
    let some v ← IO.getEnv n | throwError "{n} is not set"
    return v
  let threads := (← get "CONSILEAN_THREADS").toNat!
  let pairs := (← IO.FS.lines (← get "CONSILEAN_PAIRS")).map (·.splitOn "\t")
  let wanted := Std.HashSet.ofList (pairs.toList.map (·[0]!))
  let mut seeds : Std.HashMap String Expr := {}
  for entry in ← System.FilePath.readDir (← get "CONSILEAN_SEEDS") do
    unless entry.path.extension == some "olean" do continue
    for ci in (← readModuleData entry.path).1.constants do
      if wanted.contains ci.name.toString then seeds := seeds.insert ci.name.toString ci.type
  let later := (← readLater threads (← get "CONSILEAN_LATER")).facts.foldl (fun m (n, t) => m.insert n.toString t) ({} : Std.HashMap String Expr)
  let lib ← coarseIndex threads (← readFacts (← get "CONSILEAN_NAMES"))
  say s!"{pairs.size} pairs, {seeds.size} seeds"
  let ask (types : Array (String × Expr)) : MetaM (Std.HashMap String (Option String)) := do
    let answers ← inParallel threads types.size fun i => coarseStep lib types[i]!.2
    return (types.zip answers).foldl (fun m ((n, _), a) => m.insert n a) {}
  let names := (Std.HashSet.ofList (pairs.toList.map (·[1]!))).toArray
  let ofLater ← ask (names.map fun n => (n, later[n]!))
  let ofSeed ← ask seeds.toArray
  let rows := pairs.map fun p =>
    let (state, by_) := match ofLater[p[1]!]!, ofSeed[p[0]!]! with
      | some n, _ => ("later theorem in one step", n)
      | none, some n => ("one step", n)
      | none, none => ("hit", "")
    s!"{p[0]!}\t{p[1]!}\t{state}\t{by_}\n"
  IO.FS.writeFile (← get "CONSILEAN_OUT") (String.join rows.toList)
  say s!"{pairs.size} pairs done"
