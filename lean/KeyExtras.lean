import Mathlib

/-!
# What the two key files leave out

For `to_additive` and `to_dual`, writes to the file named by `CONSILEAN_OUT`, with the name of the
key as a suffix:

* `levels`, a constant, and how its universe levels move, as cycles counted from 1;
* `argument`, a constant, and the argument, counted from 1, that says whether the constant is
  translated at all. `0` when it always is;
* `fixed` or `free`, a type that Mathlib marks as never or always translated.

Constants that are theorems are left out: their entries are the answers.
-/

open Lean Mathlib.Tactic

/-- The two versions of Mathlib keep these marks in different fields. -/
def mark? (data : Translate.TranslateData) (env : Environment) (name : Name) : Option Bool := by
  first
  | exact data.doTranslateAttr.find? env name
  | exact (data.dontTranslateAttr.find? env name).map fun _ => false

def writeExtras (data : Translate.TranslateData) (file : String) : CoreM Unit := do
  let env ← getEnv
  let mut lines := #[]
  for (source, info) in (SimplePersistentEnvExtension.getState data.translations env).get do
    if env.find? source matches some (.thmInfo _) then continue
    let moves := info.reorder.univReorder
    unless moves.isEmpty do
      let cycles := ", ".intercalate <| moves.map fun c => " ".intercalate (c.1.map fun i => toString (i + 1))
      lines := lines.push s!"levels\t{source}\t{cycles}"
    let place := match info.relevantArg with
      | .noArg => 0
      | .arg n => n + 1
    lines := lines.push s!"argument\t{source}\t{place}"
  for (name, _) in env.constants.toList do
    if let some free := mark? data env name then
      lines := lines.push s!"{if free then "free" else "fixed"}\t{name}\t"
  IO.FS.writeFile file ("\n".intercalate ("kind\tname\tvalue" :: (lines.qsort (· < ·)).toList) ++ "\n")

run_cmd Elab.Command.liftCoreM do
  let some out ← IO.getEnv "CONSILEAN_OUT" | throwError "CONSILEAN_OUT is not set"
  writeExtras ToAdditive.data (out ++ ".to_additive")
  writeExtras ToDual.data (out ++ ".to_dual")
