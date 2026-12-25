import Mathlib
import Seeds

/-!
How hard some seeds of Sprint 16 are for bounded automation, and which constants they mention. Runs on the older
Mathlib. Reads the seeds from `CONSILEAN_NAMES`, one name on each line, and their shards from the folder `CONSILEAN_SEEDS`.
Each of `simp_all`, `aesop` and `grind` gets a limit in thousands of heartbeats, `CONSILEAN_LIMIT`. Writes to
`CONSILEAN_OUT`: seed, tactic that proved it or `none`, thousands of heartbeats spent, size, constants.
Heartbeats and not seconds, so that a busy machine changes nothing.
-/

open Lean Meta Elab Consilean.Seeds

def attempt (type : Expr) (levels : List Name) (tac : TSyntax `tactic) (limit : Nat) : MetaM (Bool × Nat) := do
  let start ← IO.getNumHeartbeats
  let ok ← limited limit false <| withoutModifyingState <| Term.TermElabM.run' <| Term.withLevelNames levels do
    let goal ← mkFreshExprMVar type
    let (_, m) ← goal.mvarId!.intros
    let rest ← Tactic.run m (Tactic.evalTactic tac)
    let proof ← instantiateMVars goal
    return rest.isEmpty && !proof.hasSorry && !proof.hasExprMVar
  return (ok, min limit (((← IO.getNumHeartbeats) - start) / 1000))

def effort (f : Fact) (limit : Nat) : MetaM String := do
  let mut spent := 0
  let mut by_ := "none"
  for (name, tac) in [("simp_all", ← `(tactic| simp_all)), ("aesop", ← `(tactic| aesop (config := { warnOnNonterminal := false }))), ("grind", ← `(tactic| grind))] do
    let (ok, n) ← attempt f.type f.levels tac limit
    spent := spent + n
    if ok then
      by_ := name
      break
  return "\t".intercalate [f.id, by_, toString spent, toString f.type.sizeWithoutSharing, " ".intercalate (f.type.getUsedConstants.map toString).toList]

set_option maxHeartbeats 0 in
run_meta do
  let get (n : String) : MetaM String := do
    let some v ← IO.getEnv n | throwError "{n} is not set"
    return v
  let threads := (← get "CONSILEAN_THREADS").toNat!
  let limit := (← get "CONSILEAN_LIMIT").toNat!
  let wanted := Std.HashSet.ofList (← IO.FS.lines (← get "CONSILEAN_NAMES")).toList
  let shards := (((← System.FilePath.readDir (← get "CONSILEAN_SEEDS")).map (·.path)).filter (·.extension == some "olean")).qsort (·.toString < ·.toString)
  let mut facts : Array Fact := #[]
  for s in shards do
    let (data, _) ← readModuleData s
    for ci in data.constants do
      if let .thmInfo v := ci then
        if wanted.contains v.name.toString then
          facts := facts.push { id := v.name.toString, levels := v.levelParams, type := v.type, proof := v.value, area := .anonymous, parents := #[], level := 0 }
  let facts' := facts
  let rows ← inParallel threads facts'.size fun i => effort facts'[i]! limit
  IO.FS.writeFile (← get "CONSILEAN_OUT") (String.join (rows.map (· ++ "\n")).toList)
  say s!"{rows.size} seeds"
