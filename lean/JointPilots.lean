import Mathlib
import Joint

/-!
The seeds of the pilots of Sprint 21 that Sprint 22 has to find again: made by rule 1, of good form, with a rare notion that is gone. Reads the names of the
theorems from `CONSILEAN_NAMES` and the folders of the pilots from `CONSILEAN_PILOTS`, with colons between. Writes to `CONSILEAN_OUT`: the theorem whose
hypothesis is proved, the one that proves it, hash and size of the seed, notion. The first pilot has to be drawn again after the repair of the filters.
-/

open Lean Meta Consilean.Seeds

set_option maxHeartbeats 0 in
run_meta do
  let get (n : String) : MetaM String := do
    let some v ← IO.getEnv n | throwError "{n} is not set"
    return v
  let env ← getEnv
  let ns := Notions.of (← readFacts (← get "CONSILEAN_NAMES"))
  let mut out := #[]
  let mut once : Std.HashSet String := {}
  for folder in (← get "CONSILEAN_PILOTS").splitOn ":" do
    let mut rows := #[]
    for entry in ← System.FilePath.readDir folder do
      if entry.path.extension == some "tsv" then rows := rows ++ (← IO.FS.lines entry.path).map (·.splitOn "\t")
    rows := rows.filter fun r => r[1]! == "discharge" && r[6]! == "ok"
    let seeds ← readSeeds folder (Std.HashSet.ofList (rows.map (·[0]!)).toList)
    for r in rows do
      let some seed := seeds[r[0]!]? | continue
      let some b := env.find? r[8]!.toName | continue
      let some c := headOf b.type | continue
      if ns.isRare env c && !seed.type.getUsedConstants.contains c then
        let line := s!"{r[7]!}\t{r[8]!}\t{r[5]!}\t{r[4]!}\t{c}\n"
        unless once.contains line do
          once := once.insert line
          out := out.push line
  IO.FS.writeFile (← get "CONSILEAN_OUT") (String.join (out.qsort (· < ·)).toList)
  say s!"{out.size} seeds of the pilots have a rare notion that is gone"
