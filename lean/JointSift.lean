import Mathlib
import Joint

/-!
The slow checks of Sprint 21 from the top of a list down, until enough seeds have passed. Reads rows of a seed and its notions from `CONSILEAN_CHOSEN`, in
order. `CONSILEAN_ENOUGH` seeds are enough, and each notion counts for at most `CONSILEAN_CAP` of them. A seed whose notion has had its share is
passed over. The seeds are in the folder `CONSILEAN_SEEDS`. The library is the theorems named in `CONSILEAN_NAMES` and, if it is set, the seeds of the
folder `CONSILEAN_KEPT`. Adds rows to `CONSILEAN_OUT` as they come, in the format of `SearchSift.lean`. A seed that is already there is not looked at again. So
it can be stopped and started again, and several lists can share the file.
-/

open Lean Meta Elab Consilean.Seeds

/-- As in `SearchSift.lean`. -/
def attempt (type : Expr) (levels : List Name) (tac : TSyntax `tactic) (limit : Nat) : MetaM Bool :=
  limited limit false <| withoutModifyingState <| Term.TermElabM.run' <| Term.withLevelNames levels do
    let goal ← mkFreshExprMVar type
    let (_, m) ← goal.mvarId!.intros
    let rest ← Tactic.run m (Tactic.evalTactic tac)
    let proof ← instantiateMVars goal
    return rest.isEmpty && !proof.hasSorry && !proof.hasExprMVar

/-- As in `SearchSift.lean`. -/
def sift (env : Environment) (lib : Index) (ctx : Simp.Context) (procs : Simp.SimprocsArray) (f : Fact) (limit : Nat) : MetaM (String × String × Option Expr) := do
  if let some n ← coarseEither env lib f.type then return ("one step", n, none)
  let some t ← simplified ctx procs f.type | return ("simp", "", none)
  if t != f.type then
    if let some n ← coarseEither env lib t then return ("one step after simp", n, none)
  if let some what ← idleHypothesis env lib ctx procs f.type then return ("idle hypothesis", what, none)
  for (name, tac) in [("simp_all", ← `(tactic| simp_all)), ("aesop", ← `(tactic| aesop (config := { warnOnNonterminal := false }))), ("grind", ← `(tactic| grind))] do
    if ← attempt f.type f.levels tac limit then return ("automation", name, none)
  return ("kept", "", some t)

structure Passed where
  seen : Std.HashSet String := {}
  share : Std.HashMap String Nat := {}
  total : Nat := 0
  deriving Inhabited

def Passed.isFull (p : Passed) (notions : List String) (cap : Nat) : Bool := notions.any (p.share.getD · 0 ≥ cap)

def Passed.add (p : Passed) (notions : List String) (digest : String) (cap : Nat) : Passed :=
  if p.isFull notions cap || p.seen.contains digest then p
  else { seen := p.seen.insert digest, share := notions.foldl (fun m c => m.insert c (m.getD c 0 + 1)) p.share, total := p.total + 1 }

set_option maxHeartbeats 0 in
run_meta do
  let get (n : String) : MetaM String := do
    let some v ← IO.getEnv n | throwError "{n} is not set"
    return v
  let start ← IO.monoMsNow
  let deadline := start + 1000 * (← get "CONSILEAN_SECONDS").toNat!
  let threads := (← get "CONSILEAN_THREADS").toNat!
  let limit := (← get "CONSILEAN_LIMIT").toNat!
  let enough := (← get "CONSILEAN_ENOUGH").toNat!
  let cap := (← get "CONSILEAN_CAP").toNat!
  let out ← get "CONSILEAN_OUT"
  let queue := (← IO.FS.lines (← get "CONSILEAN_CHOSEN")).filterMap fun l => match l.splitOn "\t" with
    | [n, notions] => some (n, notions.splitOn "|")
    | _ => none
  let mut before : Std.HashMap String (String × String) := {}
  if ← System.FilePath.pathExists out then
    for l in ← IO.FS.lines out do
      let [n, state, _, hash, size, _] := l.splitOn "\t" | continue
      before := before.insert n (state, s!"{hash} {size}")
  let done := before
  let seeds ← readSeeds (← get "CONSILEAN_SEEDS") (Std.HashSet.ofList ((queue.map (·.1)).filter (!done.contains ·)).toList)
  let kept ← match ← IO.getEnv "CONSILEAN_KEPT" with
    | some folder => do
      let names ← (← System.FilePath.readDir folder).filterMapM fun e => do
        unless e.path.extension == some "olean" do return none
        return some ((← readModuleData e.path).1.constNames.map toString)
      pure (← readSeeds folder (Std.HashSet.ofList names.flatten.toList)).valuesArray
    | none => pure #[]
  let lib ← coarseIndex threads ((← readFacts (← get "CONSILEAN_NAMES")) ++ kept)
  let (ctx, procs) ← simpSetup
  let env ← getEnv
  let handle ← IO.FS.Handle.mk out .append
  let lock ← Std.Mutex.new ()
  let passed ← IO.mkRef ({} : Passed)
  say s!"ready to sift from the top: {queue.size} seeds in line, {done.size} done before, {kept.size} kept before"
  let worked : Array Nat ← inParallel threads queue.size fun i => do
    let (name, notions) := queue[i]!
    let now ← passed.get
    if now.total ≥ enough || now.isFull notions cap then return 0
    if let some (what, digest) := done[name]? then
      if what == "kept" then passed.modify (·.add notions digest cap)
      return 0
    if (← IO.monoMsNow) > deadline then return 0
    let start ← IO.monoMsNow
    let (what, by_, t) ← match seeds[name]? with
      | some f => withoutModifyingState (sift env lib ctx procs f limit)
      | none => pure ("missing", "", none)
    let (hash, size) := match t with
      | some t => (t.hash, t.sizeWithoutSharing)
      | none => (0, 0)
    if what == "kept" then passed.modify (·.add notions s!"{hash} {size}" cap)
    let spent := (← IO.monoMsNow) - start
    lock.atomically do
      handle.putStrLn s!"{name}\t{what}\t{by_}\t{hash}\t{size}\t{spent}"
      handle.flush
    if i % 200 == 0 then say s!"at {i} of {queue.size}: {(← passed.get).total} passed"
    return 1
  say s!"sifted {worked.foldl (· + ·) 0} seeds: {(← passed.get).total} passed, {enough} wanted, at most {cap} for each notion"
