import Mathlib
import Search

/-!
Draws seeds and saves all of them. Reads the names of the theorems from `CONSILEAN_NAMES`, how many proofs use each from
`CONSILEAN_USES`, how the first parent is drawn from `CONSILEAN_FIRST` (`even` or `used`), the level from `CONSILEAN_LEVEL`,
the first shard and the number of shards from `CONSILEAN_SHARDS`, draws for each shard from `CONSILEAN_DRAWS`, and a deadline in seconds from
`CONSILEAN_SECONDS`. Writes to the folder `CONSILEAN_OUT`. Prints no seed.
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
  let draws := (← get "CONSILEAN_DRAWS").toNat!
  let deadline := start + 1000 * (← get "CONSILEAN_SECONDS").toNat!
  let mut uses : Std.HashMap String Nat := {}
  for line in ← IO.FS.lines (← get "CONSILEAN_USES") do
    if let [n, k] := line.splitOn "\t" then uses := uses.insert n k.toNat!
  let facts ← readFacts (← get "CONSILEAN_NAMES")
  let lib ← buildIndex threads facts
  let env ← getEnv
  let parents := facts.filter (isParent env)
  let used := (← get "CONSILEAN_FIRST") == "used"
  let urn := Urn.of parents fun f => if used then uses.getD f.id 0 + 1 else 1
  say s!"ready to draw: {facts.size} theorems, {parents.size} parents of weight {urn.total}"
  let count ← IO.mkRef 0
  let made ← inParallel threads number fun i => do
    let n ← shardPlain #[lib] urn.pick 1 draws deadline out s!"{first + i}" (first + i)
    let done ← count.modifyGet fun c => (c + 1, c + 1)
    if done % 20 == 0 then say s!"{done} of {number} shards"
    return n
  say s!"{(made.filterMap id).foldl (· + ·) 0} seeds in {(made.filter (·.isSome)).size} shards"
