import Mathlib

/-! Asks `exact?` about filled holes. Reads names of statements from `CONSILEAN_NAMES`, one per
line, and the statements from the file `CONSILEAN_PROOFS`, which is read and never imported, so
no search can find the translated proofs. Writes `name<TAB>answer<TAB>statement<TAB>used` to
`CONSILEAN_OUT`. Answers: closed, not closed, out of time (60 seconds).

`Consilean.Statement.…` has its instances unfolded, as `Mul.mul a b`. `Consilean.Shown.…` is
the same statement as its author would write it, where the finder has one. The search looks for
`a * b` and `1`, so what is left of the usual notation is put back first. The result must be
equal by definition. -/

open Lean Meta Elab

/-- `Mul.mul a b` back to `a * b`, and so on, for the operations that rule U takes apart. -/
def notation_ (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    let args := e.getAppArgs
    let binary (class_ inst : Name) : MetaM TransformStep := do
      if args.size != 4 then return .done e
      let α := args[0]!
      return .done (← mkAppOptM class_ #[α, α, α, some (← mkAppOptM inst #[α, args[1]!]), args[2]!, args[3]!])
    let mixed (class_ inst : Name) : MetaM TransformStep := do
      if args.size != 5 then return .done e
      let result := if class_ == ``HPow.hPow then args[0]! else args[1]!
      return .done (← mkAppOptM class_ #[args[0]!, args[1]!, result, some (← mkAppOptM inst #[args[0]!, args[1]!, args[2]!]), args[3]!, args[4]!])
    -- `NPow.npow n a` is `a ^ n`, and `NSMul.nsmul n a` is `n • a`.
    let multiple (class_ inst toClass : Name) : MetaM TransformStep := do
      if args.size != 4 then return .done e
      let inner ← mkAppOptM toClass #[args[0]!, args[1]!]
      let number ← inferType args[2]!
      let (x, y, α, β) := if class_ == ``HPow.hPow then (args[3]!, args[2]!, args[0]!, number) else (args[2]!, args[3]!, number, args[0]!)
      return .done (← mkAppOptM class_ #[α, β, args[0]!, some (← mkAppOptM inst #[α, β, inner]), x, y])
    match e.getAppFn.constName? with
    | some ``Mul.mul => binary ``HMul.hMul ``instHMul
    | some ``Add.add => binary ``HAdd.hAdd ``instHAdd
    | some ``Sub.sub => binary ``HSub.hSub ``instHSub
    | some ``Div.div => binary ``HDiv.hDiv ``instHDiv
    | some ``Mod.mod => binary ``HMod.hMod ``instHMod
    | some ``Append.append => binary ``HAppend.hAppend ``instHAppendOfAppend
    | some ``Pow.pow => mixed ``HPow.hPow ``instHPow
    | some ``SMul.smul => mixed ``HSMul.hSMul ``instHSMul
    | some ``VAdd.vadd => mixed ``HVAdd.hVAdd ``instHVAdd
    | some ``One.one => if args.size == 2 then return .done (← mkAppOptM ``OfNat.ofNat #[args[0]!, mkRawNatLit 1, some (← mkAppOptM ``One.toOfNat1 #[args[0]!, args[1]!])]) else return .done e
    | some ``Zero.zero => if args.size == 2 then return .done (← mkAppOptM ``OfNat.ofNat #[args[0]!, mkRawNatLit 0, some (← mkAppOptM ``Zero.toOfNat0 #[args[0]!, args[1]!])]) else return .done e
    | some ``NPow.npow => multiple ``HPow.hPow ``instHPow ``NPow.toPow
    | some ``ZPow.zpow => multiple ``HPow.hPow ``instHPow ``ZPow.toPow
    | some ``NSMul.nsmul => multiple ``HSMul.hSMul ``instHSMul ``NSMul.toSMul
    | some ``ZSMul.zsmul => multiple ``HSMul.hSMul ``instHSMul ``ZSMul.toSMul
    | _ => return .done e)

/-- With the notation, if that is the same statement. -/
def readable (type : Expr) : MetaM Expr := do
  try
    let better ← notation_ type
    check better
    if ← withTransparency .all (isDefEq type better) then return better else return type
  catch _ => return type

def oneLine (f : Format) : String :=
  " ".intercalate (((f.pretty (width := 1000000)).split Char.isWhitespace).toList.map (·.toString) |>.filter (· != ""))

/-- The constant at the head of what the search found, under binders. -/
partial def headOf (e : Expr) : String :=
  match e.consumeMData with
  | .lam _ _ b _ => headOf b
  | e => match e.getAppFn with
    | .const n _ => n.toString
    | .mdata _ f => headOf f
    | _ => ""

def search (type : Expr) : TermElabM (Bool × String) := do
  let goal ← mkFreshExprMVar type
  let rest ← Tactic.run goal.mvarId! (Tactic.evalTactic (← `(tactic| exact?)))
  if !rest.isEmpty then return (false, "")
  let proof ← instantiateMVars goal
  if proof.hasExprMVar || proof.hasSorry then return (false, "")
  return (true, headOf proof)

set_option maxHeartbeats 0 in
run_meta do
  let some list ← IO.getEnv "CONSILEAN_NAMES" | throwError "CONSILEAN_NAMES is not set"
  let some proofs ← IO.getEnv "CONSILEAN_PROOFS" | throwError "CONSILEAN_PROOFS is not set"
  let some out ← IO.getEnv "CONSILEAN_OUT" | throwError "CONSILEAN_OUT is not set"
  let (data, _) ← readModuleData proofs
  let mut statements : Std.HashMap String DefinitionVal := {}
  for ci in data.constants do
    if let .defnInfo v := ci then statements := statements.insert v.name.toString v
  let context ← readThe Core.Context
  let state ← getThe Core.State
  let mut lines := #["name\tanswer\tstatement\tused"]
  for name in ← IO.FS.lines list do
    if name.isEmpty then continue
    let shown := name.replace "Consilean.Statement." "Consilean.Shown."
    let some v := statements[shown]? <|> statements[name]? | throwError "no statement {name}"
    let token ← IO.CancelToken.new
    let finished ← IO.mkRef false
    let seconds : Nat := 60
    let timer ← IO.asTask (prio := .dedicated) do
      for _ in [0:seconds * 10] do
        if ← finished.get then return
        IO.sleep 100
      token.set
    let type ← readable v.value
    let text ← try pure (oneLine (← ppExpr type)) catch _ => pure "(the statement could not be printed)"
    let job : CoreM (Bool × String) := (Term.TermElabM.run' (Term.withLevelNames v.levelParams (search type))).run'
    -- A run of its own, so that an interruption ends this search and nothing else.
    let answer ← (job.toIO { context with cancelTk? := some token } { state with messages := {} } : IO _).toBaseIO
    let late ← token.isSet
    finished.set true
    discard <| IO.wait timer
    let (verdict, used) := match answer with
      | .ok ((true, used), _) => ("closed", used)
      | _ => (if late then "out of time" else "not closed", "")
    lines := lines.push s!"{name}\t{verdict}\t{text}\t{used}"
  IO.FS.writeFile out ("\n".intercalate lines.toList ++ "\n")
