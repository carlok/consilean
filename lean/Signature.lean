import Mathlib

/-!
What Mathlib states, to compare two copies of it for Sprint 15. Writes one line for each constant that has a
place in the source to `CONSILEAN_OUT`: `name<TAB>kind<TAB>type<TAB>names of variables<TAB>axioms`. The type is a hash that
sees the order of arguments and which of them are implicit, and not the names of variables or universe
levels. Axioms are given for the names in `CONSILEAN_NAMES` only.
-/

open Lean

def infos : Expr → List UInt64
  | .forallE _ d b i => hash i :: infos d ++ infos b
  | .lam _ d b _ => infos d ++ infos b
  | .app f a => infos f ++ infos a
  | .mdata _ e => infos e
  | _ => []

def binderNames : Expr → List String
  | .forallE n _ b i => (if i.isInstImplicit then "_" else n.eraseMacroScopes.toString) :: binderNames b
  | .mdata _ e => binderNames e
  | _ => []

def kind : ConstantInfo → String
  | .thmInfo _ => "theorem" | .defnInfo _ => "definition" | .axiomInfo _ => "axiom" | .inductInfo _ => "type"
  | .ctorInfo _ => "constructor" | .recInfo _ => "recursor" | .opaqueInfo _ => "opaque" | .quotInfo _ => "quotient"

run_cmd do
  let some list ← IO.getEnv "CONSILEAN_NAMES" | throwError "CONSILEAN_NAMES is not set"
  let some out ← IO.getEnv "CONSILEAN_OUT" | throwError "CONSILEAN_OUT is not set"
  let wanted := Std.HashSet.ofList (← IO.FS.lines list).toList
  let env ← getEnv
  let mut lines := #[]
  for (n, ci) in env.constants.map₁ do
    let some i := env.getModuleIdxFor? n | continue
    unless (`Mathlib).isPrefixOf env.header.moduleNames[i.toNat]! do continue
    let asked := wanted.contains n.toString
    unless asked || (declRangeExt.find? (level := .server) env n).isSome do continue
    let type := ci.type.instantiateLevelParams ci.levelParams ((List.range ci.levelParams.length).map fun k => .param (.num `u k))
    let axioms ← if asked then pure (" ".intercalate ((← collectAxioms n).map toString).toList) else pure ""
    lines := lines.push s!"{n}\t{kind ci}\t{mixHash type.hash (hash (infos type))}\t{" ".intercalate (binderNames ci.type)}\t{axioms}"
  IO.FS.writeFile out ("\n".intercalate (lines.qsort (· < ·)).toList ++ "\n")
