import Mathlib
import Holes
import Seeds

/-!
Which later theorems the seeds of Sprint 16 prove in one step. Runs on the older Mathlib. Reads the names of its
theorems from `CONSILEAN_NAMES`, the later statements from `CONSILEAN_LATER` and the shards from the
folder `CONSILEAN_SEEDS`. Writes `<CONSILEAN_OUT>.later`, for each later theorem whether it can be read here and
whether one older theorem proves it, and `<CONSILEAN_OUT>.hits`, a seed and a later theorem on each line.
Prints no name.
-/

open Lean Meta Consilean.Seeds

structure Later where
  name : String
  type : Expr
  state : String
  deriving Inhabited

def judge (lib : Index) (name : String) (type : Expr) : MetaM Later := do
  if (Consilean.Holes.missing? (← getEnv) type).isSome then return { name, type, state := "missing constant" }
  let fine ← limited 200000 false do
    check type
    isProp type
  unless fine do return { name, type, state := "not a statement here" }
  if (← lib.oneStep type).isSome then return { name, type, state := "one step" }
  return { name, type, state := "open" }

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
  let start ← IO.monoMsNow
  let threads := (← get "CONSILEAN_THREADS").toNat!
  let out ← get "CONSILEAN_OUT"
  let lib ← buildIndex threads (← readFacts (← get "CONSILEAN_NAMES"))
  say s!"index ready"
  let statements ← Consilean.Holes.readStatements (← get "CONSILEAN_LATER")
  let later ← inParallel threads statements.size fun i => do
    let (n, _, type) := statements[i]!
    judge lib n.toString type
  IO.FS.writeFile (out ++ ".later") ("\n".intercalate (later.map fun l => s!"{l.name}\t{l.state}").toList ++ "\n")
  let wanted := later.filter (·.state == "open")
  say s!"{later.size} later theorems, {wanted.size} open"
  let shards := ((← System.FilePath.readDir (← get "CONSILEAN_SEEDS")).map (·.path)).filter (·.extension == some "olean")
  let shards := shards.qsort (·.toString < ·.toString)
  let rows ← inParallel threads shards.size fun i => do
    let facts ← seedsOf shards[i]!
    let mut ix : Index := {}
    for f in facts do ix := ix.add f { (← keysOf f) with sides := #[] }
    let mut rows : Array String := #[]
    for l in wanted do
      for j in ← ix.allSteps l.type do rows := rows.push s!"{facts[j]!.id}\t{l.name}"
    return rows
  IO.FS.writeFile (out ++ ".hits") (String.join (rows.flatten.map (· ++ "\n")).toList)
  say s!"{shards.size} shards"
