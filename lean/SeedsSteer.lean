import Mathlib
import Steer

/-!
Draws seeds in two ways on the older Mathlib and compares them with the later theorems. `even`: every first parent has the same
chance. `used`: its chance grows with the number of older proofs that use it. Reads the names of the theorems
from `CONSILEAN_NAMES`, the later statements from `CONSILEAN_LATER`, the number of proofs that use each theorem from `CONSILEAN_USES`, the first pair
of shards and the number of pairs from `CONSILEAN_SHARDS`, draws for each shard from `CONSILEAN_DRAWS`, and a deadline in seconds
from `CONSILEAN_SECONDS`. Writes to the folder `CONSILEAN_OUT`. Prints and logs no hit.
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
  let [first, pairs] := ((← get "CONSILEAN_SHARDS").splitOn " ").map (·.toNat!) | throwError "CONSILEAN_SHARDS"
  let draws := (← get "CONSILEAN_DRAWS").toNat!
  let deadline := start + 1000 * (← get "CONSILEAN_SECONDS").toNat!
  let mut uses : Std.HashMap String Nat := {}
  for line in ← IO.FS.lines (← get "CONSILEAN_USES") do
    if let [n, k] := line.splitOn "\t" then uses := uses.insert n k.toNat!
  let facts ← readFacts (← get "CONSILEAN_NAMES")
  let lib ← buildIndex threads facts
  let env ← getEnv
  let parents := facts.filter (isParent env)
  let later ← readLater threads (← get "CONSILEAN_LATER")
  let used := Urn.of parents fun f => uses.getD f.id 0 + 1
  say s!"ready: {parents.size} parents of weight {used.total}, {later.facts.size} later theorems"
  let count ← IO.mkRef 0
  let made ← inParallel threads (2 * pairs) fun i => do
    let number := first + i / 2
    let n ← if i % 2 == 0 then shardAgainst lib later (fun g => return (← pick g parents).get!) draws deadline out s!"even.{number}" number
      else shardAgainst lib later used.pick draws deadline out s!"used.{number}" number
    let done ← count.modifyGet fun c => (c + 1, c + 1)
    if done % 20 == 0 then say s!"{done} of {2 * pairs} shards"
    return n
  say s!"{(made.filterMap id).foldl (· + ·) 0} seeds in {(made.filter (·.isSome)).size} shards"
