import Mathlib
import Sound

/-!
Asks everything about the seeds that seem to prove a later theorem once more, with proofs that the kernel has seen. Reads pairs of a seed and a later
theorem from `CONSILEAN_PAIRS`, the seeds from the compiled files in the folders `CONSILEAN_SEEDS`, with a colon between them, the later statements from `CONSILEAN_LATER`
and the names of the older theorems from `CONSILEAN_NAMES`. Writes to `CONSILEAN_OUT`: seed, later theorem, `proved` or `refused`, the older theorem
that proves the seed in one step, the one that proves the later theorem, and `simp` if `simp` proves the seed. Prints no name.
-/

open Lean Meta Consilean.Seeds

set_option maxHeartbeats 0 in
run_meta do
  let get (n : String) : MetaM String := do
    let some v ← IO.getEnv n | throwError "{n} is not set"
    return v
  let threads := (← get "CONSILEAN_THREADS").toNat!
  let pairs := (← IO.FS.lines (← get "CONSILEAN_PAIRS")).map (·.splitOn "\t")
  let wanted := Std.HashSet.ofList (pairs.toList.map (·[0]!))
  let mut extended ← getEnv
  let mut read : Std.HashMap String Fact := {}
  let folders := (← get "CONSILEAN_SEEDS").splitOn ":"
  for entry in (← folders.toArray.mapM fun (f : String) => System.FilePath.readDir f).flatten do
    unless entry.path.extension == some "olean" do continue
    for ci in (← readModuleData entry.path).1.constants do
      let .thmInfo v := ci | continue
      if !wanted.contains v.name.toString || read.contains v.name.toString then continue
      if let .ok next := extended.addDeclCore 0 1000 (.thmDecl v) none then
        extended := next
        read := read.insert v.name.toString { id := v.name.toString, levels := v.levelParams, type := v.type, area := .anonymous,
                                                proof := mkConst v.name (v.levelParams.map mkLevelParam), parents := #[], level := 1 }
  let later := (← readLater threads (← get "CONSILEAN_LATER")).facts.foldl (fun m (n, t) => m.insert n.toString t) ({} : Std.HashMap String Expr)
  let lib ← coarseIndex threads (← readFacts (← get "CONSILEAN_NAMES"))
  say s!"ready to verify {pairs.size} pairs of {read.size} seeds"
  let env := extended
  -- A check that says yes to everything is worth nothing.
  if accepted env (mkConst ``False) (mkConst ``True.intro) then throwError "a wrong proof was accepted"
  let seeds := read
  let proved ← inParallel threads pairs.size fun i => do
    let p := pairs[i]!
    let (some f, some t) := (seeds[p[0]!]?, later[p[1]!]?) | return "missing"
    return if ← reallyProves env f t then "proved" else "refused"
  let ask (types : Array (String × Expr)) (job : Expr → MetaM String) : MetaM (Std.HashMap String String) := do
    let answers ← inParallel threads types.size fun i => job types[i]!.2
    return (types.zip answers).foldl (fun m ((n, _), a) => m.insert n a) {}
  let step (t : Expr) : MetaM String := return (← coarseStep env lib t).getD ""
  let ofSeed ← ask (seeds.toArray.map fun (n, f) => (n, f.type)) step
  let names := (Std.HashSet.ofList (pairs.toList.map (·[1]!))).toArray
  let ofLater ← ask (names.filterMap fun n => later[n]?.map (n, ·)) step
  let (ctx, procs) ← simpSetup
  let simps ← ask (seeds.toArray.map fun (n, f) => (n, f.type)) fun t => return if ← bySimp ctx procs t then "simp" else ""
  let rows := (pairs.zip proved).map fun (p, state) =>
    "\t".intercalate [p[0]!, p[1]!, state, ofSeed.getD p[0]! "", ofLater.getD p[1]! "", simps.getD p[0]! ""] ++ "\n"
  IO.FS.writeFile (← get "CONSILEAN_OUT") (String.join rows.toList)
  say s!"verified {pairs.size} pairs"
