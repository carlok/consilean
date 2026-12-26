import Mathlib
import Search

/-!
The slow checks on chosen seeds. Reads their names from `CONSILEAN_CHOSEN`, the compiled files of the shards from the folder
`CONSILEAN_SEEDS`, and the names of the theorems from `CONSILEAN_NAMES`. A seed falls out if a theorem of the library proves it in one step,
before or after `simp` has seen it and read from either side, with a proof that the kernel accepts, if a hypothesis always holds or never, or if `simp`, `simp_all`, `aesop` or `grind` proves it. Each of the last three gets a limit in
thousands of heartbeats, `CONSILEAN_LIMIT`. Writes to `CONSILEAN_OUT`: seed, `kept` or why not, what proved it, hash and size of the
simplified statement, milliseconds.
-/

open Lean Meta Elab Consilean.Seeds

/-- As in `SeedsEffort.lean`. -/
def attempt (type : Expr) (levels : List Name) (tac : TSyntax `tactic) (limit : Nat) : MetaM Bool :=
  limited limit false <| withoutModifyingState <| Term.TermElabM.run' <| Term.withLevelNames levels do
    let goal ← mkFreshExprMVar type
    let (_, m) ← goal.mvarId!.intros
    let rest ← Tactic.run m (Tactic.evalTactic tac)
    let proof ← instantiateMVars goal
    return rest.isEmpty && !proof.hasSorry && !proof.hasExprMVar

def sift (env : Environment) (lib : Index) (ctx : Simp.Context) (procs : Simp.SimprocsArray) (f : Fact) (limit : Nat) : MetaM (String × String × Option Expr) := do
  if let some n ← coarseEither env lib f.type then return ("one step", n, none)
  let some t ← simplified ctx procs f.type | return ("simp", "", none)
  if t != f.type then
    if let some n ← coarseEither env lib t then return ("one step after simp", n, none)
  if let some what ← idleHypothesis env lib ctx procs f.type then return ("idle hypothesis", what, none)
  for (name, tac) in [("simp_all", ← `(tactic| simp_all)), ("aesop", ← `(tactic| aesop (config := { warnOnNonterminal := false }))), ("grind", ← `(tactic| grind))] do
    if ← attempt f.type f.levels tac limit then return ("automation", name, none)
  return ("kept", "", some t)

set_option maxHeartbeats 0 in
run_meta do
  let get (n : String) : MetaM String := do
    let some v ← IO.getEnv n | throwError "{n} is not set"
    return v
  let threads := (← get "CONSILEAN_THREADS").toNat!
  let limit := (← get "CONSILEAN_LIMIT").toNat!
  let names := (← IO.FS.lines (← get "CONSILEAN_CHOSEN"))
  let seeds ← readSeeds (← get "CONSILEAN_SEEDS") (Std.HashSet.ofList names.toList)
  let lib ← coarseIndex threads (← readFacts (← get "CONSILEAN_NAMES"))
  let (ctx, procs) ← simpSetup
  let env ← getEnv
  say s!"ready to sift {seeds.size} of {names.size} seeds"
  let rows ← inParallel threads names.size fun i => do
    let some f := seeds[names[i]!]? | return s!"{names[i]!}\tmissing\t\t0\t0\t0\n"
    let start ← IO.monoMsNow
    let (state, by_, t) ← withoutModifyingState (sift env lib ctx procs f limit)
    let (hash, size) := match t with
      | some t => (t.hash, t.sizeWithoutSharing)
      | none => (0, 0)
    return s!"{f.id}\t{state}\t{by_}\t{hash}\t{size}\t{(← IO.monoMsNow) - start}\n"
  IO.FS.writeFile (← get "CONSILEAN_OUT") (String.join rows.toList)
  say s!"sifted {names.size} seeds"
