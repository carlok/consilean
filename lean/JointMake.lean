import Mathlib
import Joint

/-!
Every pair of theorems that meets at a rare notion. Reads the names of the theorems from `CONSILEAN_NAMES`, the level from `CONSILEAN_LEVEL`, the first
shard from `CONSILEAN_FROM`, the largest number of pairs from `CONSILEAN_MOST` and a deadline in seconds from `CONSILEAN_SECONDS`. Writes to the folder
`CONSILEAN_OUT`. Prints no seed.

Level 1: both are theorems of the library. With `CONSILEAN_ONLY` only the theorems named in that file have their hypotheses proved, for the control.
Level 2 and above: one of the two is a seed from the folder `CONSILEAN_KEPT`, on either side, in the order of the rows of `CONSILEAN_KEPT_ROWS`: name,
area, theorems behind it, notions that are gone.
-/

open Lean Meta Consilean.Seeds

set_option maxHeartbeats 0 in
run_meta do
  let get (n : String) : MetaM String := do
    let some v ← IO.getEnv n | throwError "{n} is not set"
    return v
  let start ← IO.monoMsNow
  let threads := (← get "CONSILEAN_THREADS").toNat!
  let level := (← get "CONSILEAN_LEVEL").toNat!
  let from_ := (← get "CONSILEAN_FROM").toNat!
  let most := (← get "CONSILEAN_MOST").toNat!
  let out ← get "CONSILEAN_OUT"
  let deadline := start + 1000 * (← get "CONSILEAN_SECONDS").toNat!
  let facts ← readFacts (← get "CONSILEAN_NAMES")
  let lib ← buildIndex threads facts
  let env ← getEnv
  let ns := Notions.of facts
  let parents := facts.filter (isParent env)
  let mut line : Array (MetaM (Array Pair)) := #[]
  let mut size := 40
  if level == 1 then
    let only ← match ← IO.getEnv "CONSILEAN_ONLY" with
      | some file => some <$> (Std.HashSet.ofList ·.toList) <$> IO.FS.lines file
      | none => pure none
    let mut places := #[]
    for a in parents do
      if only.any (!·.contains a.id) then continue
      for (i, c) in ns.hypotheses env a.type do places := places.push (hash (a.id, i), a, i, c)
    -- In no order, so that the shards are about equally long.
    for (_, a, i, c) in places.qsort (·.1 < ·.1) do line := line.push (suppliers lib a i #[c])
  else
    size := 4
    let mut byNotion : Std.HashMap Name (Array (Fact × Nat)) := {}
    for a in parents do
      for (i, c) in ns.hypotheses env a.type do byNotion := byNotion.insert c ((byNotion.getD c #[]).push (a, i))
    let users := byNotion
    let rows := (← IO.FS.lines (← get "CONSILEAN_KEPT_ROWS")).map (·.splitOn "\t")
    let seeds ← readSeeds (← get "CONSILEAN_KEPT") (Std.HashSet.ofList (rows.map (·[0]!)).toList)
    for row in rows do
      let some f := seeds[row[0]!]? | throwError "{row[0]!} is missing"
      let seed := { f with area := row[1]!.toName, parents := (row[2]!.splitOn "|").toArray, level := level - 1 }
      let gone := ((row[3]!.splitOn "|").map String.toName).toArray
      line := line.push do
        let mut pairs := #[]
        for (i, c) in ns.hypotheses env seed.type do pairs := pairs ++ (← suppliers lib seed i (gone.push c))
        if let some c := headOf seed.type then
          if ns.isRare env c then
            for (a, i) in users.getD c #[] do
              unless seed.parents.contains a.id do pairs := pairs.push { a, b := seed, place := i, notions := gone.push c }
        return pairs
  let jobs := line
  let shards := (jobs.size + size - 1) / size
  say s!"ready to join at level {level}: {facts.size} theorems, {jobs.size} jobs in {shards} shards"
  let tried ← IO.mkRef 0
  let count ← IO.mkRef 0
  let made ← inParallel threads shards fun i => do
    let n ← shardJoint ns (jobs.extract (i * size) ((i + 1) * size)) level deadline most tried out s!"{from_ + i}"
    let done ← count.modifyGet fun c => (c + 1, c + 1)
    if done % 50 == 0 then say s!"{done} of {shards} shards, {← tried.get} pairs"
    return n
  say s!"{(made.filterMap id).foldl (· + ·) 0} seeds in {(made.filter (·.isSome)).size} shards from {← tried.get} pairs"
