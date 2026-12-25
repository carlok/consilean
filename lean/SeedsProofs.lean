import Mathlib

/-!
Which theorems each proof uses. Reads the names of theorems from `CONSILEAN_NAMES`. Writes to `CONSILEAN_OUT`, for each of them,
its row number in that file and, after a tab, the row numbers of the theorems in its proof. An auxiliary
constant that is not listed, such as `foo._proof_1`, is replaced by the constants of its own value.
-/

open Lean

partial def listedIn (env : Environment) (row : Std.HashMap Name Nat) (n : Name) : Array Nat := Id.run do
  let mut todo := [n]
  let mut seen : NameSet := {}
  let mut out := #[]
  while true do
    let c :: rest := todo | break
    todo := rest
    let some v := (env.find? c).bind (·.value? (allowOpaque := true)) | continue
    for d in v.getUsedConstants do
      if seen.contains d then continue
      seen := seen.insert d
      if let some i := row[d]? then out := out.push i
      else if d.isInternalDetail && n.isPrefixOf d then todo := d :: todo
  return out

run_cmd do
  let some list ← IO.getEnv "CONSILEAN_NAMES" | throwError "CONSILEAN_NAMES is not set"
  let some out ← IO.getEnv "CONSILEAN_OUT" | throwError "CONSILEAN_OUT is not set"
  let names := (← IO.FS.lines list)
  let byText : Std.HashMap String Nat := Std.HashMap.ofList (names.mapIdx fun i n => (n, i)).toList
  let env ← getEnv
  let mut row : Std.HashMap Name Nat := {}
  for (n, _) in env.constants.map₁ do
    if let some i := byText[n.toString]? then row := row.insert n i
  let mut lines := #[]
  for (n, i) in row do
    lines := lines.push s!"{i}\t{" ".intercalate ((listedIn env row n).map toString).toList}"
  IO.FS.writeFile out ("\n".intercalate lines.toList ++ "\n")
