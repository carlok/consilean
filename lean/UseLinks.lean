import Mathlib

/-!
# Mathlib's own `to_dual` on learned links

Reads tasks from `CONSILEAN_TASKS`, one per line: `stage<TAB>kind<TAB>source<TAB>target<TAB>order`.
Stages run one after another. Inside a stage the later of the two names decides: position of its
module among the imports, then line, then name. The kinds are

* `self`: `to_dual self (reorder := order)`,
* `link`: `to_dual existing (reorder := order) target`,
* `pair`: make the dual of a theorem under a fresh name, compare it with the target, then link the target,
* `hole`: make the dual of a theorem under a fresh name,
* `random`: compare the values, then link. It leaves nothing behind.

With `CONSILEAN_ALONE` set, a theorem leaves nothing behind either.

Writes one line per task to `CONSILEAN_OUT`, and next to it an `.olean` with every generated
declaration and a `.holes` file that tells `holes --verify` where each came from.
The definitions are the H12 amendment in `docs/PREREGISTRATION.md`.
-/

open Lean Meta Elab Command Mathlib.Tactic

namespace UseLinks

structure Task where
  stage : Nat
  kind : String
  source : Name
  target : Name
  order : String
  deriving Inhabited

def entry? (env : Environment) (n : Name) : Option (Name × String) :=
  ((SimplePersistentEnvExtension.getState ToDual.translations env).get.find? n).map fun info =>
    (info.translation, if info.reorder.reorder.isEmpty then "" else info.reorder.reorder.toString)

/-- Where a name stands in the library. A made one stands where the name above it does. -/
partial def place (n : Name) : CoreM (Nat × Nat) := do
  let env ← getEnv
  let module := ((env.getModuleIdxFor? n).map (·.toNat)).getD env.header.moduleNames.size
  return (module, ← line n)
where
  line (m : Name) : CoreM Nat := do
    match ← findDeclarationRanges? m with
    | some r => return r.range.pos.line
    | none => if m.isAtomic || m.isAnonymous then return 0 else line m.getPrefix

/-- Runs a command as if it stood in the file. An error puts everything back. Returns the messages. -/
def attempt (text : String) : CommandElabM (Bool × String) := do
  let saved ← get
  modify fun s => { s with messages := {} }
  let failed ← match Parser.runParserCategory (← getEnv) `command text with
    | .error e => pure (some s!"does not parse: {e}")
    | .ok stx => try elabCommand stx; pure none catch e => do pure (some (← e.toMessageData.toString))
  let messages := (← get).messages.toList
  let errors ← (messages.filter (·.severity == .error)).mapM fun m => m.data.toString
  let notes ← (messages.filter (·.severity != .error)).mapM fun m => m.data.toString
  let errors := failed.toList ++ errors
  if errors.isEmpty then
    modify fun s => { s with messages := saved.messages }
    return (true, " | ".intercalate notes)
  set saved
  return (false, " | ".intercalate errors)

def root (n : Name) : String := (rootNamespace ++ n).toString

def linkCommand (source target : Name) (order : String) : String :=
  let order := if order == "" then "" else s!" (reorder := {order})"
  s!"attribute [to_dual existing{order} {root target}] {root source}"

/-- Whether the statement of `b` follows by applying `a` to the variables and hypotheses of `b`. -/
partial def follows (a b : Name) : MetaM Bool := withTransparency .instances do
  let target ← getConstInfo b
  forallTelescope target.type fun xs goal => do
    let head ← mkConstWithFreshMVarLevels a
    let mut type ← inferType head
    let mut holes := #[]
    while type.isForall do
      let hole ← mkFreshExprMVar (type.bindingDomain!.instantiateRev holes)
      holes := holes.push hole
      type := type.bindingBody!
    unless ← isDefEq (type.instantiateRev holes) goal do return false
    -- Hypotheses first, since they tell what the variables are.
    let (proofs, others) ← holes.toList.partitionM fun h => do isProp (← inferType h)
    unless ← fill xs (proofs ++ others) do return false
    let proof ← instantiateMVars (mkAppN head holes)
    unless !proof.hasExprMVar && (← isTypeCorrect proof) do return false
    isDefEq (← inferType proof) goal
where
  fill (xs : Array Expr) : List Expr → MetaM Bool
    | [] => return true
    | h :: rest => do
      if !(← instantiateMVars h).isMVar then return ← fill xs rest
      let saved ← saveState
      for x in xs do
        if (← isDefEq (← inferType h) (← inferType x)) && (← isDefEq h x) then
          if ← fill xs rest then return true
        saved.restore
      return false

def sameStatement (a b : Name) : CommandElabM Bool :=
  liftTermElabM do try return (← follows a b) && (← follows b a) catch _ => return false

/-- Whether the kernel finds the translated value of the first definition equal to the second's.
The limit is the one H11 gave the kernel. With ten times as much, one pair filled 15 GiB. -/
def sameValue (a b : Name) : CommandElabM String := liftTermElabM do
  try
    let (one, two) := (← getConstInfo a, ← getConstInfo b)
    let some x := one.value? | return "no value"
    let some y := two.value? | return "no value"
    unless one.numLevelParams == two.numLevelParams do return "levels"
    let (x, _) ← Translate.applyReplacementLambda ToDual.data [] x
    let y := y.instantiateLevelParams two.levelParams (one.levelParams.map .param)
    let statement ← mkEq x y
    let proof ← mkEqRefl x
    let decl := Declaration.thmDecl { name := `UseLinks.question, levelParams := one.levelParams, type := statement, value := proof }
    let env ← getEnv
    IO.setNumHeartbeats 0
    match ← IO.lazyPure fun _ => env.addDeclCore 20000000 0 decl none with
    | .ok _ => return "equal"
    | .error .deterministicTimeout => return "out of time"
    | .error _ => return "different"
  catch _ => return "different"

def oneLine (s : String) : String := (s.map fun c => if c == '\n' || c == '\t' then ' ' else c).take 600 |>.toString

/-- Constants in an order in which each comes after those it uses. -/
partial def inOrder (made : NameMap ConstantInfo) : Array ConstantInfo :=
  ((made.foldl (init := #[]) fun acc n _ => acc.push n).foldl visit ({}, #[])).2
where
  visit (state : NameSet × Array ConstantInfo) (n : Name) : NameSet × Array ConstantInfo :=
    match made.find? n with
    | some ci => if state.1.contains n then state else
      let used := ci.getUsedConstantsAsSet.foldl (init := #[]) (·.push ·)
      let (seen, done) := used.foldl visit (state.1.insert n, state.2)
      (seen, done.push ci)
    | none => state

def main : CommandElabM Unit := do
  let some path ← IO.getEnv "CONSILEAN_TASKS" | throwError "CONSILEAN_TASKS is not set"
  let some out ← IO.getEnv "CONSILEAN_OUT" | throwError "CONSILEAN_OUT is not set"
  let alone := (← IO.getEnv "CONSILEAN_ALONE").isSome
  let before := (← getEnv).constants.map₂.foldl (init := ({} : NameSet)) fun s n _ => s.insert n
  let mut tasks := #[]
  let wanted := (← IO.FS.lines path).filter (· != "") |>.map (·.splitOn "\t")
  -- Names are read back from text through the library, so no spelling is guessed.
  let texts := wanted.foldl (init := (∅ : Std.HashSet String)) fun s row => (s.insert row[2]!).insert row[3]!
  let known := (← getEnv).constants.fold (init := (∅ : Std.HashMap String Name)) fun m n _ =>
    let t := n.toString; if texts.contains t then m.insert t n else m
  for row in wanted do
    let [stage, kind, source, target, order] := row | throwError "bad task {row}"
    let some a := known[source]? | throwError "unknown name {source}"
    let b ← if target == "" then pure .anonymous else match known[target]? with
      | some b => pure b
      | none => throwError "unknown name {target}"
    let task : Task := { stage := stage.toNat!, kind, source := a, target := b, order }
    -- Random pairs keep the order in which they were drawn.
    let (i, j) ← if kind == "random" then pure (0, tasks.size) else liftCoreM do
      let one ← place a
      if b.isAnonymous then return one
      let two ← place b
      return if one.1 < two.1 || (one.1 == two.1 && one.2 < two.2) then two else one
    tasks := tasks.push (task, i, j)
  let sorted := tasks.qsort fun (s, i, j) (t, k, l) =>
    (compare s.stage t.stage |>.then (compare i k) |>.then (compare j l) |>.then (compare s.source.toString t.source.toString)) == .lt
  let mut lines := #["stage\tkind\tsource\ttarget\torder\tbefore\tcommand\tfound\tfound_order\tmade\tsame\tdetail"]
  let mut filled := #[]
  let mut number := 0
  for (t, _, _) in sorted do
    let saved ← get
    let earlier := ((entry? saved.env t.source).map (·.1.toString)).getD ""
    let mut made := ""
    let mut same := ""
    let mut result := (true, "")
    if t.kind == "self" then
      result ← attempt s!"attribute [to_dual self (reorder := {t.order})] {root t.source}"
    else if t.kind == "link" then
      if earlier != t.target.toString then result ← attempt (linkCommand t.source t.target t.order)
    else if t.kind == "random" then
      same ← sameValue t.source t.target
      result ← attempt (linkCommand t.source t.target "")
    else
      let fresh := Name.mkSimple s!"consilean_dual_{number}"
      number := number + 1
      result ← attempt s!"attribute [to_dual {root fresh}] {root t.source}"
      if result.1 then
        made := fresh.toString
        filled := filled.push (t.source, fresh)
      if t.kind == "pair" then
        if result.1 then same := if ← sameStatement fresh t.target then "same" else "other"
        let (linked, why) ← attempt (linkCommand t.source t.target "")
        if !linked then result := (result.1, s!"{result.2} || link: {why}")
    let (found, order) := (entry? (← getEnv) t.source).getD (.anonymous, "")
    let found := if found.isAnonymous then "" else found.toString
    lines := lines.push <| "\t".intercalate [toString t.stage, t.kind, t.source.toString, if t.target.isAnonymous then "" else t.target.toString, t.order,
      earlier, if result.1 then "done" else "error", found, order, made, same, oneLine result.2]
    if t.kind == "random" || (alone && (t.kind == "pair" || t.kind == "hole")) then set saved
  IO.FS.writeFile out ("\n".intercalate lines.toList ++ "\n")
  if alone then return
  let constants := inOrder <| (← getEnv).constants.map₂.foldl (init := {}) fun m n ci => if before.contains n then m else m.insert n ci
  saveModuleData (out ++ ".olean") `UseLinks
    { isModule := false, imports := #[], constNames := constants.map (·.name), constants, extraConstNames := #[], entries := #[] }
  let rows := filled.map fun (source, name) => s!"\t{source}\t\t\t\tfilled\t{name}\t"
  IO.FS.writeFile (out ++ ".holes") ("\n".intercalate ("statement\tsource\tfrom\tto\tname\tverdict\treason\tconstant" :: rows.toList) ++ "\n")

end UseLinks

set_option Elab.async false in
run_cmd UseLinks.main
