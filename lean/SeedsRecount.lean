import Mathlib
import Sound

/-!
Which later theorems do the seeds of an earlier sprint seem to prove in one step? Looked up by the coarse shape of `Steer.lean`, since the exact
table used at the time has a blind spot. Reads the seeds from the compiled files in the folder `CONSILEAN_SEEDS` and the later statements from
`CONSILEAN_LATER`. Writes pairs of a seed and a later theorem to `CONSILEAN_OUT`, for `SeedsVerify.lean`. Prints no name.
-/

open Lean Meta Consilean.Seeds

set_option maxHeartbeats 0 in
run_meta do
  let get (n : String) : MetaM String := do
    let some v ← IO.getEnv n | throwError "{n} is not set"
    return v
  let threads := (← get "CONSILEAN_THREADS").toNat!
  let mut read : Array Fact := #[]
  for entry in ← System.FilePath.readDir (← get "CONSILEAN_SEEDS") do
    unless entry.path.extension == some "olean" do continue
    for ci in (← readModuleData entry.path).1.constants do
      if ci.name.getRoot == `Seed then
        read := read.push { id := ci.name.toString, levels := ci.levelParams, type := ci.type, area := .anonymous,
                              proof := mkConst ci.name (ci.levelParams.map mkLevelParam), parents := #[], level := 1 }
  let seeds := read
  let later ← readLater threads (← get "CONSILEAN_LATER")
  say s!"ready to recount {seeds.size} seeds against {later.facts.size} later theorems"
  let found ← inParallel threads ((seeds.size + chunk - 1) / chunk) fun i =>
    (seeds.extract (i * chunk) ((i + 1) * chunk)).mapM fun f => limited 200000 #[] do
      return (← later.provedBy f).map fun k => s!"{f.id}\t{later.facts[k]!.1}\n"
  let lines := found.flatten.flatten
  IO.FS.writeFile (← get "CONSILEAN_OUT") (String.join lines.toList)
  say s!"recounted {seeds.size} seeds: {lines.size} pairs"
