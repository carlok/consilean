import Mathlib
import Holes
import Seeds

/-!
Which later theorems some seeds prove in one step. Runs on the older Mathlib. Reads the later statements from
`CONSILEAN_LATER` and the seeds from the compiled files in the folder `CONSILEAN_SEEDS`. Writes to `CONSILEAN_OUT` a seed and a later
theorem on each line. Prints no name.
-/

open Lean Meta Consilean.Seeds

def readable (env : Environment) (type : Expr) : MetaM Bool := do
  if (Consilean.Holes.missing? env type).isSome then return false
  limited 200000 false do
    check type
    isProp type

def seedsOf (path : System.FilePath) : IO (Array Fact) := do
  let (data, _) ← readModuleData path
  return data.constants.filterMap fun
    | .thmInfo v => some { id := v.name.toString, levels := v.levelParams, type := v.type, proof := v.value, area := .anonymous, parents := #[], level := 0 }
    | _ => none

set_option maxHeartbeats 0 in
run_meta do
  let get (n : String) : MetaM String := do
    let some v ← IO.getEnv n | throwError "{n} is not set"
    return v
  let threads := (← get "CONSILEAN_THREADS").toNat!
  let env ← getEnv
  let statements ← Consilean.Holes.readStatements (← get "CONSILEAN_LATER")
  let fine ← inParallel threads statements.size fun i => readable env statements[i]!.2.2
  let wanted := (statements.zip fine).filterMap fun ((n, _, type), ok) => if ok then some (n, type) else none
  say s!"{statements.size} later theorems, {wanted.size} can be read"
  let shards := ((← System.FilePath.readDir (← get "CONSILEAN_SEEDS")).map (·.path)).filter (·.extension == some "olean")
  let shards := shards.qsort (·.toString < ·.toString)
  let rows ← inParallel threads shards.size fun i => do
    let facts ← seedsOf shards[i]!
    let mut ix : Index := {}
    for f in facts do ix := ix.add f { (← keysOf f) with sides := #[] }
    let mut rows : Array String := #[]
    for (name, type) in wanted do
      for j in ← ix.allSteps type do rows := rows.push s!"{facts[j]!.id}\t{name}"
    return rows
  IO.FS.writeFile (← get "CONSILEAN_OUT") (String.join (rows.flatten.map (· ++ "\n")).toList)
  say s!"{shards.size} shards"
