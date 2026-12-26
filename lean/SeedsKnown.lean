import Mathlib
import Holes
import Seeds

/-!
The hits of Sprint 18: seeds made from the parents that a later proof names. Runs on the older Mathlib. Reads the names of its
theorems from `CONSILEAN_NAMES`, the later statements from `CONSILEAN_LATER`, and from `CONSILEAN_TRIED` a later theorem and its two or
three parents on each line. Writes `<CONSILEAN_OUT>.state`, what became of each later theorem, `<CONSILEAN_OUT>.tsv` with a row for each
hit, and `<CONSILEAN_OUT>.olean` with their statements and proofs. Prints no name.
-/

open Lean Meta Consilean.Seeds

structure Found where
  state : String
  seeds : Array Built := #[]
  chance : Float := 0
  deriving Inhabited

/-- All ways to take one out. -/
def takeOne {α : Type} (xs : List α) : List (α × List α) :=
  (List.range xs.length).filterMap fun i => xs[i]?.map fun x => (x, xs.eraseIdx i)

def search (lib : Index) (env : Environment) (type : Expr) (parents : List Fact) : MetaM Found := do
  if (Consilean.Holes.missing? env type).isSome then return { state := "missing constant" }
  let fine ← limited 200000 false do
    check type
    isProp type
  unless fine do return { state := "not a statement here" }
  if (← lib.oneStep type).isSome then return { state := "one step" }
  let (simpCtx, procs) ← simpSetup
  let works (b : Built) : MetaM Bool := limited 20000 false <| forallTelescope type fun _ goal => proves b.fact goal
  let mut last : Array Built := #[]
  let mut anyMade := false
  for (a, rest) in takeOne parents do
    unless isParent env a do continue
    for (b, rest) in takeOne rest do
      let first ← limited 2000000 #[] (allOf lib a b)
      anyMade := anyMade || !first.isEmpty
      match rest with
      | [] => for s in first do if ← works s then last := last.push s
      | c :: _ =>
        let mut seen : Std.HashMap Expr Bool := {}
        for s in first do
          for t in ← limited 2000000 #[] (allOf lib s.fact c) do
            unless ← works t do continue
            -- Random drawing goes on only from seeds that the filters keep.
            let kept ← match seen[s.fact.type]? with
              | some k => pure k
              | none => pure (← dropped lib simpCtx procs s.fact.type).isNone
            seen := seen.insert s.fact.type kept
            if kept then last := last.push { t with chance := s.chance * t.chance }
  if last.isEmpty then return { state := if anyMade then "no seed proves it" else "no seed" }
  let mut keep : Array Built := #[]
  let mut why := ""
  let mut chance := 0.0
  for s in last do
    match ← dropped lib simpCtx procs s.fact.type with
    | some w => why := w
    | none =>
      chance := chance + s.chance
      unless keep.any (·.fact.type == s.fact.type) do keep := keep.push s
  if keep.isEmpty then return { state := s!"dropped: {why}" }
  return { state := "hit", seeds := keep, chance }

set_option maxHeartbeats 0 in
run_meta do
  let get (n : String) : MetaM String := do
    let some v ← IO.getEnv n | throwError "{n} is not set"
    return v
  let threads := (← get "CONSILEAN_THREADS").toNat!
  let out ← get "CONSILEAN_OUT"
  let env ← getEnv
  let facts ← readFacts (← get "CONSILEAN_NAMES")
  let byName : Std.HashMap String Fact := facts.foldl (fun m f => m.insert f.id f) {}
  let lib ← buildIndex threads facts
  say s!"index ready, {(facts.filter (isParent env)).size} first parents"
  let statements : Std.HashMap String Expr :=
    (← Consilean.Holes.readStatements (← get "CONSILEAN_LATER")).foldl (fun m (n, _, t) => m.insert n.toString t) {}
  let rows := (← IO.FS.lines (← get "CONSILEAN_TRIED")).map fun l => (l.splitOn "\t")
  let found ← inParallel threads rows.size fun i => do
    let name :: parents := rows[i]! | return { state := "empty row" }
    let some type := statements[name]? | return { state := "no statement" }
    let known := parents.filterMap (byName[·]?)
    if known.length != parents.length then return { state := "unknown parent" }
    let r ← limited 20000000 { state := "out of time" } (withoutModifyingState (search lib env type known))
    if i % 50 == 0 then say s!"{i} of {rows.size}"
    return r
  IO.FS.writeFile (out ++ ".state") (String.join (((rows.zip found).map fun (r, f) => s!"{r.head!}\t{r.length - 1}\t{f.state}\t{f.seeds.size}\n")).toList)
  let mut g := mkStdGen 0
  let mut hits : Array Fact := #[]
  let mut lines := #[]
  for (r, f) in rows.zip found do
    if f.seeds.isEmpty then continue
    let (j, g') := randNat g 0 (f.seeds.size - 1)
    g := g'
    let s := f.seeds[j]!
    let fact := { s.fact with id := s!"Hit.{hits.size}" }
    hits := hits.push fact
    lines := lines.push ("\t".intercalate [fact.id, toString fact.level, s.rule, toString fact.type.sizeWithoutSharing, "|".intercalate fact.parents.toList, r.head!, toString f.chance])
  saveFacts (out ++ ".olean") hits
  IO.FS.writeFile (out ++ ".tsv") (String.join (lines.map (· ++ "\n")).toList)
  say s!"{rows.size} tried, {hits.size} hits"
