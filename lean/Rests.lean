import Mathlib

/-! What definitions rest on. Starts from the names in `CONSILEAN_NAMES`, one per line, and follows
the constants of types, constructors and values, except into theorems. The kind `instance` is for
a definition that gives a structure such as an order or a category. Writes `name<TAB>kind<TAB>constants of the type and
constructors<TAB>constants of the value` to `CONSILEAN_OUT`, one line each. -/

open Lean

set_option maxHeartbeats 0 in run_meta do
  let some list ← IO.getEnv "CONSILEAN_NAMES" | throwError "CONSILEAN_NAMES is not set"
  let some out ← IO.getEnv "CONSILEAN_OUT" | throwError "CONSILEAN_OUT is not set"
  let wanted := Std.HashSet.ofList ((← IO.FS.lines list).toList.filter (· != ""))
  let env ← getEnv
  let isTheorem (n : Name) : Bool := env.find? n matches some (.thmInfo _)
  -- A constructor, field or recursor counts as its type.
  let whole (n : Name) : Name := match env.find? n with
    | some (.ctorInfo v) => v.induct
    | some (.recInfo v) => v.getMajorInduct
    | _ => ((env.getProjectionFnInfo? n).bind fun p => match env.find? p.ctorName with
      | some (.ctorInfo v) => some v.induct
      | _ => none).getD n
  let used (es : Array Expr) : Array Name := Id.run do
    let mut seen : NameSet := {}
    let mut found := #[]
    for e in es do
      for n in e.getUsedConstants do
        let n := whole n
        if !seen.contains n && !isTheorem n then
          seen := seen.insert n
          found := found.push n
    return found
  let mut todo := env.constants.fold (init := #[]) fun acc n _ => if wanted.contains n.toString then acc.push n else acc
  let mut seen : NameSet := todo.foldl (·.insert ·) {}
  let mut lines := #[]
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    let some ci := env.find? c | continue
    let (kind, types, values) := match ci with
      | .inductInfo v => ("type", #[v.type] ++ v.ctors.toArray.filterMap fun (k : Name) => (env.find? k).map fun (d : ConstantInfo) => d.type, #[])
      | .defnInfo v => ("definition", #[v.type], #[v.value])
      | _ => ("other", #[ci.type], #[])
    -- `isClass?` sees through names such as `SmallCategory`.
    let kind := if kind == "definition" && (← Meta.isClass? ci.type).isSome then "instance" else kind
    let types := (used types).filter (· != c)
    let values := (used values).filter (· != c)
    let text (ns : Array Name) : String := " ".intercalate (ns.map fun (n : Name) => s!"{n}").toList
    lines := lines.push s!"{c}\t{kind}\t{text types}\t{text values}"
    for n in types ++ values do
      if !seen.contains n then
        seen := seen.insert n
        todo := todo.push n
  IO.FS.writeFile out ("\n".intercalate (lines.qsort (· < ·)).toList ++ "\n")
