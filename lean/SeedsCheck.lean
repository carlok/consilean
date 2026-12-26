import Mathlib

/-!
Gives chosen seeds to the kernel again, in a process that did not make them. Reads their names from
`CONSILEAN_NAMES` and the shards from the folder `CONSILEAN_SEEDS`. Writes to `CONSILEAN_OUT`: seed, `accepted` or the
reason, axioms.
-/

open Lean

run_cmd Elab.Command.liftCoreM do
  let some list ← IO.getEnv "CONSILEAN_NAMES" | throwError "CONSILEAN_NAMES is not set"
  let some seeds ← IO.getEnv "CONSILEAN_SEEDS" | throwError "CONSILEAN_SEEDS is not set"
  let some out ← IO.getEnv "CONSILEAN_OUT" | throwError "CONSILEAN_OUT is not set"
  let wanted := Std.HashSet.ofList (← IO.FS.lines list).toList
  let mut lines := #[]
  let env ← getEnv
  -- A check that accepts a wrong proof is worth nothing.
  let wrong : Declaration := .thmDecl { name := `Seeds.wrong, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }
  if (env.addDeclCore 0 1000 wrong none).isOk then throwError "a wrong proof was accepted"
  for entry in ← System.FilePath.readDir seeds do
    unless entry.path.extension == some "olean" do continue
    let (data, _) ← readModuleData entry.path
    for ci in data.constants do
      let .thmInfo v := ci | continue
      unless wanted.contains v.name.toString do continue
      match env.addDeclCore 0 1000 (.thmDecl v) none with
      | .error _ => lines := lines.push s!"{v.name}\trefused\t"
      | .ok next =>
        setEnv next
        let axioms ← collectAxioms v.name
        setEnv env
        lines := lines.push s!"{v.name}\taccepted\t{" ".intercalate (axioms.map toString).toList}"
  IO.FS.writeFile out (String.join (lines.map (· ++ "\n")).toList)
