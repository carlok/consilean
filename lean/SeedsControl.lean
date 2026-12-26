import Mathlib
import Steer

/-!
Two checks of `Steer.lean`. The hits of Sprint 18, from the folder `CONSILEAN_SEEDS`, must be found and must count, nearly all of them. And shard 59 of
Sprint 18, drawn again, must give the one random hit of that sprint. Writes to `CONSILEAN_OUT` a line for each hit of Sprint 18:
its name, what became of it, and the later theorem. Writes the shard next to it. Other variables are those of `SeedsSteer.lean`.
-/

open Lean Meta Consilean.Seeds

set_option maxHeartbeats 0 in
run_meta do
  let get (n : String) : MetaM String := do
    let some v ← IO.getEnv n | throwError "{n} is not set"
    return v
  let threads := (← get "CONSILEAN_THREADS").toNat!
  let out ← get "CONSILEAN_OUT"
  let facts ← readFacts (← get "CONSILEAN_NAMES")
  let lib ← buildIndex threads facts
  let env ← getEnv
  let parents := facts.filter (isParent env)
  let later ← readLater threads (← get "CONSILEAN_LATER")
  say s!"ready: {later.facts.size} later theorems"
  let (data, _) ← readModuleData s!"{← get "CONSILEAN_SEEDS"}/hits.olean"
  let seeds := data.constants.filterMap fun
    | .thmInfo v => some ({ id := v.name.toString, levels := v.levelParams, type := v.type, proof := v.value, area := .anonymous, parents := #[], level := 1 } : Fact)
    | _ => none
  let rows ← inParallel threads (seeds.size + 1) fun i => do
    if h : i < seeds.size then
      let (simpCtx, procs) ← simpSetup
      (← later.provedBy seeds[i]).mapM fun k => return s!"{seeds[i].id}\t{← judge lib later simpCtx procs seeds[i] k}\t{later.facts[k]!.1}\n"
    else
      discard <| shardAgainst lib later (fun g => return (← pick g parents).get!) 400 (1000 * 1000000000) out "even.59" 59
      return #[]
  IO.FS.writeFile s!"{out}/control.tsv" (String.join rows.flatten.toList)
  say s!"{seeds.size} seeds"
