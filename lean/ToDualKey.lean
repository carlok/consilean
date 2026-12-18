import Mathlib

/-!
# The `to_dual` key

Writes the state of `Mathlib.Tactic.ToDual.translations` to the file named by
`CONSILEAN_GOLD_OUT`, in the format of `lean/ToAdditiveKey.lean`. The table stores a pair
in both directions. Both rows are written.
-/

open Lean Mathlib.Tactic

run_cmd do
  let some out ← IO.getEnv "CONSILEAN_GOLD_OUT" | throwError "CONSILEAN_GOLD_OUT is not set"
  let entries := (SimplePersistentEnvExtension.getState ToDual.translations (← getEnv)).get
  let mut lines := #["source\ttarget\treorder\tuniverse_reorder"]
  for (source, info) in entries do
    let r := info.reorder
    let args := if r.reorder.isEmpty then "" else r.reorder.toString
    lines := lines.push <| "\t".intercalate
      [source.toString, info.translation.toString, args, if r.univReorder.isEmpty then "0" else "1"]
  IO.FS.writeFile out ("\n".intercalate lines.toList ++ "\n")
