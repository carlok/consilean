import Mathlib
import Seeds

/-!
Makes the seeds of Sprint 16 on the older Mathlib. A shard has seeds of levels 1 to 3 and depends on its
number only, so shards can run at the same time and again. Reads the names of the theorems from `CONSILEAN_NAMES`,
the first shard and the number of shards from `CONSILEAN_SHARDS`, draws per level and shard from
`CONSILEAN_DRAWS`, and a deadline in seconds from `CONSILEAN_SECONDS`. Writes to the folder
`CONSILEAN_OUT`, for each shard, `<shard>.olean` with statements and proofs, `<shard>.tsv` with one row for each seed,
and `<shard>.counts` with what became of the draws.
-/

open Lean Meta Consilean.Seeds

set_option maxHeartbeats 0 in
run_meta do
  let get (n : String) : MetaM String := do
    let some v ← IO.getEnv n | throwError "{n} is not set"
    return v
  let start ← IO.monoMsNow
  let threads := (← get "CONSILEAN_THREADS").toNat!
  let out ← get "CONSILEAN_OUT"
  let [first, number] := ((← get "CONSILEAN_SHARDS").splitOn " ").map (·.toNat!) | throwError "CONSILEAN_SHARDS"
  let draws := (((← get "CONSILEAN_DRAWS").splitOn " ").map (·.toNat!)).toArray
  let deadline := start + 1000 * (← get "CONSILEAN_SECONDS").toNat!
  let facts ← readFacts (← get "CONSILEAN_NAMES")
  say s!"{facts.size} theorems"
  let lib ← buildIndex threads facts
  let env ← getEnv
  let parents := facts.filter fun f =>
    (env.getModuleIdxFor? f.id.toName).any (fun i => env.header.moduleNames[i.toNat]!.getRoot == `Mathlib) && !Linter.isDeprecated env f.id.toName
  say s!"index ready, {parents.size} parents"
  let sizes ← inParallel threads number fun i => shard lib parents draws deadline out (first + i)
  say s!"{sizes.foldl (· + ·) 0} seeds in {sizes.size} shards"
