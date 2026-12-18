import AnonymousHash

/-!
# Holes between theories

    holes --recipe <file> --table <hashes.tsv> [--hide <names.txt>] [--threads <n>] <out> <module> [<module> ...]
    holes --verify <n> <out> <report.tsv> <module> [<module> ...]

Two classes with one anonymous hash have the same shape. This program learns, from pairs of
theorems the library already has on both sides, which constant of one theory stands for which
constant of the other. It translates the theorems of one theory, keeps the translations that the
kernel accepts as statements and that the library does not have, and translates their proofs.
The definitions are the H8 amendments in `docs/PREREGISTRATION.md`. No gold key is read.

`--hide` lists theorems that the run must treat as missing. Then only holes that have the
statement of a hidden theorem are filled.

Writes `<out>.theories`, `<out>.attempts`, `<out>.holes`, `<out>.hidden`, and `<out>.olean` with
the statements of all holes and every translated proof.
-/

open Lean hiding Ptr

namespace Consilean.Holes

open Consilean.AnonymousHash

instance : Hashable H := ⟨fun h => h.a⟩

/-! ## Statements up to what does not matter -/

/-- Binder kinds and binder names go. With `univs`, universe levels go too. -/
unsafe def bare (univs : Bool) (e : Expr) : StateM (Std.HashMap Ptr Expr) Expr := do
  match e with
  | .sort _ => return if univs then .sort 0 else e
  | .const n _ => return if univs then .const n [] else e
  | .bvar _ | .lit _ | .fvar _ | .mvar _ => return e
  | .mdata _ b => bare univs b
  | _ =>
    if let some r := (← get)[AnonymousHash.Ptr.mk e]? then return r
    let r ← match e with
      | .app f x => pure <| .app (← bare univs f) (← bare univs x)
      | .lam _ t b _ => pure <| .lam `_ (← bare univs t) (← bare univs b) .default
      | .forallE _ t b _ => pure <| .forallE `_ (← bare univs t) (← bare univs b) .default
      | .letE _ t v b nd => pure <| .letE `_ (← bare univs t) (← bare univs v) (← bare univs b) nd
      | .proj c i s => pure <| .proj c i (← bare univs s)
      | _ => pure e
    modify (·.insert ⟨e⟩ r)
    return r

/-- The order of hypotheses of `Mathlib.Tactic.DuplicateDecls.sortBinders` at the pin
(Copyright (c) 2026 Jovan Gerbscheid, Apache 2.0), on terms without universe levels. Ties keep
the last variable, as there. -/
unsafe def sortHypotheses (e : Expr) : Expr := Id.run do
  let mut body := e
  let mut remaining : Array (Option Expr) := #[]
  let mut vars : Array Expr := #[]
  repeat
    let .forallE _ t b _ := body | break
    let var := Expr.fvar ⟨.num `hyp vars.size⟩
    remaining := remaining.push (some t)
    vars := vars.push var
    body := b.instantiate1 var
  let mut sorted : Array Expr := #[]
  for _ in [0:vars.size] do
    let mut chosen : Option (Nat × Expr) := none
    for i in [0:vars.size] do
      if let some type := remaining[i]! then
        if type.hasFVar then continue
        if let some (_, t) := chosen then
          if type.quickLt t then continue
        chosen := some (i, type)
    let some (i, type) := chosen | return panic! "every hypothesis depends on another"
    sorted := sorted.push type
    remaining := remaining.set! i none
    let close (e : Expr) := (e.liftLooseBVars 0 1).abstract #[vars[i]!]
    remaining := remaining.map (·.map close)
    body := close body
  return sorted.foldr (init := body) fun type e => .forallE `_ type e .default

/-- Two theorems state the same when these keys are equal: hypotheses in any order, binder
kinds and universe levels aside. This decides what is a hole. -/
unsafe def statementKey (e : Expr) : H :=
  (hashTerms ⟨[], [], {}, true⟩ Tag.thm [sortHypotheses ((bare true e).run {}).1]).h

/-- Universe parameters by first use. A shared subterm is visited once. -/
unsafe def levelOrder (e : Expr) : Array Name :=
  ((go e).run ({}, #[])).2.2
where
  go (e : Expr) : StateM (Std.HashMap Ptr Unit × Array Name) Unit := do
    match e with
    | .sort l => level l
    | .const _ us => us.forM level
    | .bvar _ | .lit _ | .fvar _ | .mvar _ => return
    | .mdata _ b => go b
    | _ =>
      if (← get).1.contains ⟨e⟩ then return
      modify fun (s, p) => (s.insert ⟨e⟩ (), p)
      match e with
      | .app f x => go f; go x
      | .lam _ t b _ | .forallE _ t b _ => go t; go b
      | .letE _ t v b _ => go t; go v; go b
      | .proj _ _ b => go b
      | _ => return
  level (l : Level) : StateM (Std.HashMap Ptr Unit × Array Name) Unit := do
    match l with
    | .succ l => level l
    | .max a b | .imax a b => level a; level b
    | .param n => modify fun (s, p) => (s, if p.contains n then p else p.push n)
    | _ => return

/-- Equal keys mean that one theorem can be applied in place of the other: hypotheses in the
same order, universe parameters numbered by first use. -/
unsafe def applyKey (e : Expr) : H :=
  namedHash (levelOrder e).toList [((bare false e).run {}).1]

/-! ## Terms -/

/-- The constants of a term in the order of first use, names in primitive projections included. -/
unsafe def constantsIn (es : List Expr) : Array Name :=
  ((es.forM go).run ({}, {}, #[])).2.2.2
where
  add (n : Name) : StateM (Std.HashMap Ptr Unit × Std.HashSet Name × Array Name) Unit :=
    modify fun (s, seen, out) => if seen.contains n then (s, seen, out) else (s, seen.insert n, out.push n)
  go (e : Expr) : StateM (Std.HashMap Ptr Unit × Std.HashSet Name × Array Name) Unit := do
    match e with
    | .const n _ => add n
    | .sort _ | .bvar _ | .lit _ | .fvar _ | .mvar _ => return
    | .mdata _ b => go b
    | _ =>
      if (← get).1.contains ⟨e⟩ then return
      modify fun (s, r) => (s.insert ⟨e⟩ (), r)
      match e with
      | .app f x => go f; go x
      | .lam _ t b _ | .forallE _ t b _ => go t; go b
      | .letE _ t v b _ => go t; go v; go b
      | .proj c _ b => add c; go b
      | _ => return

/-- What a constant becomes. `levels` gives, for each universe parameter of the image, the
position among those of the original. None keeps them all in place. An auxiliary definition
can also become its translated value, over its own universe parameters. -/
structure Image where
  name : Name
  levels : Option (Array (Option Nat)) := none
  value : Option (List Name × Expr) := none
  deriving Inhabited

unsafe def swap (f : Std.HashMap Name Image) (e : Expr) : StateM (Std.HashMap Ptr Expr) Expr := do
  match e with
  | .const n us =>
    let some i := f[n]? | return e
    let us := match i.levels with
      | none => us
      | some ls => (ls.map fun p => (p.bind (us[·]?)).getD .zero).toList
    if let some (ps, v) := i.value then return v.instantiateLevelParams ps us
    return .const i.name us
  | .sort _ | .bvar _ | .lit _ | .fvar _ | .mvar _ => return e
  | .mdata _ b => swap f b
  | _ =>
    if let some r := (← get)[AnonymousHash.Ptr.mk e]? then return r
    let r ← match e with
      | .app g x => pure <| e.updateApp! (← swap f g) (← swap f x)
      | .lam _ t b _ => pure <| e.updateLambdaE! (← swap f t) (← swap f b)
      | .forallE _ t b _ => pure <| e.updateForallE! (← swap f t) (← swap f b)
      | .letE _ t v b _ => pure <| e.updateLetE! (← swap f t) (← swap f v) (← swap f b)
      | .proj c i s => pure <| .proj ((f[c]?.map (·.name)).getD c) i (← swap f s)
      | _ => pure e
    modify (·.insert ⟨e⟩ r)
    return r

unsafe structure Reading where
  to : Std.HashMap Name Name := {}
  from_ : Std.HashMap Name Name := {}
  seen : Std.HashMap (Ptr × Ptr) Unit := {}
  out : Array (Name × Name) := #[]

/-- Walks two terms of one shape and pairs their constants. None when the pairs are not
one-to-one, or when the shapes differ after all. -/
unsafe def readPair (a b : Expr) : Option (Array (Name × Name)) :=
  let (ok, s) := (go a b).run {}
  if ok then some s.out else none
where
  add (c d : Name) : StateM Reading Bool := do
    let s ← get
    match s.to[c]?, s.from_[d]? with
    | some d', some c' => return d == d' && c == c'
    | none, none =>
      set { s with to := s.to.insert c d, from_ := s.from_.insert d c, out := s.out.push (c, d) }
      return true
    | _, _ => return false
  go (a b : Expr) : StateM Reading Bool := do
    match a, b with
    | .const c _, .const d _ => add c d
    | .sort _, .sort _ => return true
    | .bvar i, .bvar j => return i == j
    | .lit x, .lit y => return x == y
    | _, _ =>
      if (← get).seen.contains (⟨a⟩, ⟨b⟩) then return true
      modify fun s => { s with seen := s.seen.insert (⟨a⟩, ⟨b⟩) () }
      match a, b with
      | .app f x, .app g y => go f g <&&> go x y
      | .lam _ t x _, .lam _ u y _ | .forallE _ t x _, .forallE _ u y _ => go t u <&&> go x y
      | .letE _ t v x _, .letE _ u w y _ => go t u <&&> go v w <&&> go x y
      | .proj c i x, .proj d j y => if i == j then add c d <&&> go x y else return false
      | _, _ => return false

/-! ## What every theory shares -/

structure Table where
  /-- Constants with one hash have one number. -/
  shape : Array Nat := #[]
  theorem_ : ByteArray := .empty
  auxiliary : ByteArray := .empty
  /-- The constants in the hashed terms, as rows. -/
  deps : Array (Array Nat) := #[]

def readTable (path : System.FilePath) (names : Array Name) : IO Table := do
  let mut t : Table := {}
  let mut shapes : Std.HashMap String Nat := {}
  let handle ← IO.FS.Handle.mk path .read
  discard handle.getLine
  for n in names do
    let [name, _, kind, _, aux, _, hash, deps] := ((← handle.getLine).dropEndWhile '\n').toString.splitOn "\t"
      | throw <| IO.userError s!"{path} ends before {n}"
    if name != n.toString then throw <| IO.userError s!"{path} has {name} in place of {n}"
    let shape := shapes.getD hash shapes.size
    shapes := shapes.insert hash shape
    let deps := if deps.isEmpty then #[] else (deps.splitOn ",").toArray.map (·.toNat!)
    t := { t with
      shape := t.shape.push shape
      theorem_ := t.theorem_.push (if kind == "theorem" then 1 else 0)
      auxiliary := t.auxiliary.push (if aux == "1" then 1 else 0)
      deps := t.deps.push deps }
  if !(← handle.getLine).isEmpty then throw <| IO.userError s!"{path} has more rows than the environment"
  return t

/-- Results in the order of the jobs. -/
def inParallel {α : Type} (threads jobs : Nat) (job : Nat → IO α) : IO (Array α) := do
  let next ← IO.mkRef 0
  let workers ← (List.range threads).mapM fun _ => IO.asTask (prio := .dedicated) do
    let mut out : Array (Nat × α) := #[]
    repeat
      let i ← next.modifyGet fun i => (i, i + 1)
      if i ≥ jobs then break
      out := out.push (i, ← job i)
    return out
  let mut all : Array (Nat × α) := #[]
  for w in workers do all := all ++ (← IO.ofExcept w.get)
  return (all.qsort fun x y => x.1 < y.1).map (·.2)

structure Shared where
  ctx : Ctx
  orders : Orders
  inverse : Orders
  names : Array Name
  row : Std.HashMap Name Nat
  table : Table
  /-- Inductive types and definitions by shape. -/
  members : Std.HashMap Nat (Array Nat) := {}
  /-- All constants in the original terms, proofs included, as rows. -/
  raw : Array (Array Nat) := #[]
  axioms : Array Name := #[]
  /-- For each constant the axioms it rests on, one bit each. -/
  rests : Array Nat := #[]
  hidden : ByteArray := .empty
  /-- For the visible theorems, the first one with a key. -/
  byApply : Std.HashMap H Nat := {}
  byStatement : Std.HashMap H Nat := {}
  /-- The statements of hidden theorems, with their rows. None when nothing is hidden. -/
  wanted : Option (Std.HashMap H (Array Nat)) := none

def Shared.isHidden (sh : Shared) (n : Name) : Bool :=
  match sh.row[n]? with
  | some r => sh.hidden.get! r == 1
  | none => false

/-- Terms after the definitional rules. Over the step limit, the original terms. -/
def settled (ctx : Ctx) (es : List Expr) : List Expr :=
  ((rewriteTerms ctx {} es).1).getD (((rewriteTerms { ctx with recipe := {} } {} es).1).getD es)

/-- Terms after all rules. -/
unsafe def arranged (sh : Shared) (env : Environment) (es : List Expr) : List Expr :=
  arrangeTerms env sh.orders (settled { sh.ctx with env } es)

/-- Translated terms with the library's own argument order, after the definitional rules
once more, and the same terms after rule O. -/
unsafe def finished (sh : Shared) (env : Environment) (es : List Expr) : List Expr × List Expr :=
  let es := settled { sh.ctx with env } (arrangeTerms env sh.inverse es)
  (es, arrangeTerms env sh.orders es)

/-! ## The kernel -/

/-- Lean's own default for one declaration. -/
def heartbeats : USize := 200000000

def describe : Kernel.Exception → String
  | .deterministicTimeout => "out of time"
  | .excessiveMemory => "out of memory"
  | .deepRecursion => "too deep"
  | .interrupted => "interrupted"
  | .appTypeMismatch .. => "application type mismatch"
  | .declTypeMismatch .. => "the proof proves something else"
  | .unknownConstant _ c => s!"unknown constant {c}"
  | .funExpected .. => "function expected"
  | .typeExpected .. => "type expected"
  | .letTypeMismatch .. => "let type mismatch"
  | .exprTypeMismatch .. => "type mismatch"
  | .invalidProj .. => "bad projection"
  | .thmTypeIsNotProp .. => "not a proposition"
  | .other m => m
  | _ => "refused"

/-- The kernel's answer for a declaration. The limit counts allocations, not seconds. -/
def ask (env : Environment) (decl : Declaration) : IO (Except String Environment) := do
  IO.setNumHeartbeats 0
  let answer ← IO.lazyPure fun _ => env.addDeclCore heartbeats 0 decl none
  return answer.mapError describe

def statementDecl (name : Name) (levelParams : List Name) (type : Expr) : DefinitionVal :=
  { name, levelParams, type := .sort .zero, value := type, hints := .opaque, safety := .safe }

/-! ## One theory pair -/

structure Filled where
  info : TheoremVal
  source : Name
  /-- Axioms of the library it rests on, as bits. -/
  rests : Nat
  deriving Inhabited

structure Hole where
  key : H
  source : Name
  type : Expr
  levelParams : List Name
  /-- The name of the proof, or why there is none. -/
  verdict : Except String Name := .error "not tried\t"
  /-- The same statement as a person would write it, if the kernel finds the two equal. -/
  shown : Option Expr := none

structure Work where
  env : Environment
  dictionary : Std.HashMap Name Name
  prefix_ : Name
  images : Std.HashMap Name (Except String Image) := {}
  /-- By row. 1: rests on no constant that changes. 2: does. 3: being looked at. -/
  neutral : ByteArray
  filled : Std.HashMap Name Filled := {}
  order : Array Name := #[]

abbrev WM := ReaderT Shared (StateT Work IO)

def changes (c : Name) : WM Bool :=
  return (((← get).dictionary[c]?).any (· != c))

/-- The type a constructor, field or recursor belongs to. -/
def typeOf? (env : Environment) (c : Name) : Option Name :=
  if let some p := env.getProjectionFnInfo? c then
    match env.find? p.ctorName with
    | some (.ctorInfo v) => some v.induct
    | _ => none
  else match env.find? c with
    | some (.ctorInfo v) => some v.induct
    | some (.recInfo _) => some c.getPrefix
    | _ => none

/-- Adds the types of constructors, fields and recursors that have an entry. An entry of the
type itself stays. Types whose parts go to different types get none. -/
def withTypes (env : Environment) (words : Std.HashMap Name Name) : Std.HashMap Name Name := Id.run do
  let mut found : Std.HashMap Name (Option Name) := {}
  for (c, d) in words.toList do
    let (some t, some u) := (typeOf? env c, typeOf? env d) | continue
    if words.contains t then continue
    found := found.alter t fun
      | none => some (some u)
      | some before => some (if before == some u then before else none)
  return found.fold (init := words) fun m t u => match u with
    | some u => m.insert t u
    | none => m

/-- Whether no constant that the dictionary changes is below this one. -/
partial def isNeutral (r : Nat) : WM Bool := do
  let seen := (← get).neutral.get! r
  if seen != 0 then return seen != 2
  let sh ← read
  modify fun w => { w with neutral := w.neutral.set! r 3 }
  let mut ok := !(← changes sh.names[r]!)
  if ok then
    for d in sh.table.deps[r]! do
      if !(← isNeutral d) then
        ok := false
        break
  modify fun w => { w with neutral := w.neutral.set! r (if ok then 1 else 2) }
  return ok

def stop (reason : String) (c : Name) : Except String Image := .error s!"{reason}\t{c}"

mutual

/-- What a constant of a proof becomes. -/
unsafe def image (c : Name) : WM (Except String Image) := do
  if let some r := (← get).images[c]? then return r
  let r ← findImage c
  modify fun w => { w with images := w.images.insert c r }
  return r

unsafe def findImage (c : Name) : WM (Except String Image) := do
  let sh ← read
  if let some d := (← get).dictionary[c]? then
    return if sh.isHidden d then stop "hidden" d else .ok { name := d }
  let some r := sh.row[c]? | return stop "unknown" c
  if !sh.isHidden c then
    if ← isNeutral r then return .ok { name := c }
  let some ci := sh.ctx.env.find? c | return stop "unknown" c
  match ← roleOf sh.ctx.env c ci with
  | .part block tag i j =>
    let found ← partImage c block tag i j
    match ci, found with
    | .thmInfo v, .error _ => theoremImage c v
    | _, _ => return found
  | _ => match ci with
    | .thmInfo v => theoremImage c v
    | .inductInfo _ => twin c ci
    | .defnInfo v => match ← twin c ci with
      | .ok i => return .ok i
      | .error e => if sh.table.auxiliary.get! r == 1 then unfolded c v else return .error e
    | _ => return stop "no counterpart" c

/-- A constructor, recursor or field goes to the same part of the image of its type. -/
unsafe def partImage (c : Name) (block : List Name) (tag : UInt64) (i j : Nat) : WM (Except String Image) := do
  let sh ← read
  let env := sh.ctx.env
  let some type := block[i]? | return stop "no counterpart" c
  match ← image type with
  | .error e => return .error e
  | .ok t =>
    let some (.inductInfo v) := env.find? t.name | return stop "no counterpart" c
    let found := if tag == Tag.roleCtor then v.ctors[j]?
      else if tag == Tag.roleRec then some (mkRecName t.name)
      else (getStructureInfo? env t.name).bind fun info => info.getProjFn? j
    let some d := found | return stop "no counterpart" c
    let (some x, some y) := (sh.row[c]?, sh.row[d]?) | return stop "no counterpart" c
    if sh.table.shape[x]! != sh.table.shape[y]! || sh.isHidden d then return stop "no counterpart" c
    return .ok { name := d }

/-- The translated value of an auxiliary definition, to stand in its place. -/
unsafe def unfolded (c : Name) (v : DefinitionVal) : WM (Except String Image) := do
  let sh ← read
  if v.safety != .safe then return stop "no counterpart" c
  let [value] := arranged sh sh.ctx.env [v.value] | return stop "unknown" c
  match ← imagesOf [value] with
  | .error e => return .error e
  | .ok map => return .ok { name := c, value := some (v.levelParams, ((swap map value).run {}).1) }

/-- The definition or inductive type of the library whose terms are the translated ones.
Definitions with the same terms can stand for each other, so the first one will do. Types
cannot, so there must be only one. -/
unsafe def twin (c : Name) (ci : ConstantInfo) : WM (Except String Image) := do
  let sh ← read
  let env := sh.ctx.env
  let es := arranged sh env (← originalTerms env ci)
  match ← imagesOf (es.map id) [c] with
  | .error e => return .error e
  | .ok map =>
    let mut found : Array Name := #[]
    for r in (sh.members[sh.table.shape[sh.row[c]!]!]?).getD #[] do
      let d := sh.names[r]!
      if sh.hidden.get! r == 1 then continue
      let some di := env.find? d | continue
      if !sameKind ci di then continue
      let there := arranged sh env (← originalTerms env di)
      let here := (finished sh env ((es.mapM (swap (map.insert c { name := d }))).run {}).1).2
      if namedHash ci.levelParams here == namedHash di.levelParams there then
        if ci matches .defnInfo _ then return .ok { name := d }
        found := found.push d
    if found.size > 1 then return stop "several counterparts" c
    let some d := found[0]? | return stop "no counterpart" c
    return .ok { name := d }
where
  sameKind : ConstantInfo → ConstantInfo → Bool
    | .inductInfo v, .inductInfo w => v.all.length == 1 && w.all.length == 1
    | .defnInfo _, .defnInfo _ => true
    | _, _ => false

/-- Images of all constants of some terms. Stops at the first without one. -/
unsafe def imagesOf (es : List Expr) (except_ : List Name := []) : WM (Except String (Std.HashMap Name Image)) := do
  let sh ← read
  let all := (constantsIn es).filter (!except_.contains ·)
  -- A theorem may need a proof of its own, so the others come first.
  let isTheorem (c : Name) : Bool := (sh.row[c]?).any (sh.table.theorem_.get! · == 1)
  let mut map : Std.HashMap Name Image := {}
  for c in all.filter (!isTheorem ·) ++ all.filter isTheorem do
    match ← image c with
    | .error e => return .error e
    | .ok i => map := map.insert c i
  return .ok map

/-- A theorem goes to the theorem of the library with the translated statement. If there is
none, its proof is translated. -/
unsafe def theoremImage (c : Name) (v : TheoremVal) : WM (Except String Image) := do
  let sh ← read
  let [t] := arranged sh sh.ctx.env [v.type] | return stop "unknown" c
  match ← imagesOf [t] with
  | .error e => return .error e
  | .ok map =>
    let ([type], [key]) := finished sh (← get).env [((swap map t).run {}).1] | return stop "unknown" c
    if let some r := sh.byApply[applyKey key]? then
      let d := sh.names[r]!
      let some (.thmInfo w) := sh.ctx.env.find? d | return stop "unknown" d
      let here := levelOrder key
      let there := levelOrder (arranged sh sh.ctx.env [w.type]).head!
      let levels := w.levelParams.toArray.map fun p =>
        ((there.idxOf? p).bind (here[·]?)).bind (v.levelParams.idxOf? ·)
      return .ok { name := d, levels := some levels }
    fill c v type

/-- Translates a proof and gives it to the kernel. -/
unsafe def fill (c : Name) (v : TheoremVal) (type : Expr) : WM (Except String Image) := do
  let sh ← read
  let [value] := arranged sh sh.ctx.env [v.value] | return stop "unknown" c
  match ← imagesOf [value] with
  | .error e => return .error e
  | .ok map =>
    let w ← get
    let [value] := arrangeTerms w.env sh.inverse [((swap map value).run {}).1] | return stop "unknown" c
    let info : TheoremVal := { name := w.prefix_ ++ .num .anonymous w.order.size, levelParams := v.levelParams, type, value }
    match ← ask w.env (.thmDecl info) with
    | .error e => return stop e c
    | .ok env =>
      let rests := (constantsIn [type, value]).foldl (init := 0) fun m d => m ||| match w.filled[d]? with
        | some f => f.rests
        | none => ((sh.row[d]?).map (sh.rests[·]!)).getD 0
      set { w with env, order := w.order.push info.name, filled := w.filled.insert info.name { info, source := c, rests } }
      return .ok { name := info.name }

end

/-- Takes one definition apart, and every field that is read from an instance built on it: the
power in `a ^ n` is read from `instHPow`, which reads it from the instance of the monoid. -/
partial def opened (env : Environment) (c : Name) (e : Expr) : Expr :=
  let value? (f : Expr) : Option Expr := match f.getAppFn with
    | .const n us => (env.find? n).bind fun ci => match ci with
      | .defnInfo v => some ((v.value.instantiateLevelParams v.levelParams us).beta f.getAppArgs)
      | _ => none
    | _ => none
  let rec made (ctor : Name) (f : Expr) : Nat → Option Expr
    | 0 => none
    | fuel + 1 => if f.getAppFn.constName? == some ctor then some f else (value? f).bind (made ctor · fuel)
  e.replace fun e => Id.run do
    let args := e.getAppArgs
    if let .const p _ := e.getAppFn then
      if let some info := env.getProjectionFnInfo? p then
        if let some inst := args[info.numParams]? then
          if (inst.find? (·.isConstOf c)).isSome then
            if let some v := made info.ctorName inst 8 then
              if let some field := v.getAppArgs[info.numParams + info.i]? then
                return some (opened env c (field.beta (args.extract (info.numParams + 1) args.size)))
      if p == c then return (value? e).map (opened env c)
    return none

/-- Translates a statement as its author wrote it, with instances folded, for reading and for
`exact?`. A definition without a counterpart is taken apart, and no other. The literals `1` and `0` go through `One.one` and `Zero.zero`, since a literal has no
image. None when the kernel does not find the result equal to the translation in `type`. -/
unsafe def shown? (c : Name) (type : Expr) : WM (Option Expr) := do
  let sh ← read
  let some ci := sh.ctx.env.find? c | return none
  let plain := ci.type.replace fun e => match e.getAppFnArgs with
    | (``OfNat.ofNat, #[_, _, inst]) => match inst.getAppFnArgs, inst.getAppFn with
      | (``One.toOfNat1, #[α, i]), .const _ us => some (mkApp2 (.const ``One.one us) α i)
      | (``Zero.toOfNat0, #[α, i]), .const _ us => some (mkApp2 (.const ``Zero.zero us) α i)
      | _, _ => none
    | _ => none
  let mut plain := plain
  for _ in [0:20] do
    let es := arrangeTerms sh.ctx.env sh.orders (settled { sh.ctx with recipe := { erase := true } } [plain])
    match ← imagesOf es with
    | .error e =>
      let next := opened sh.ctx.env (((e.splitOn "\t").getLast!).toName) plain
      if next == plain then return none
      plain := next
    | .ok map =>
      let env := (← get).env
      let [e] := arrangeTerms env sh.inverse ((es.mapM (swap map)).run {}).1 | return none
      -- Both are closed, and the first is known to be a statement.
      match Kernel.check env {} e, Kernel.isDefEq env {} type e with
      | .ok _, .ok true => return some e
      | _, _ => return none
  return none

/-- Whether a translated proof rests on one of the given theorems of the library. -/
unsafe def leansOn (rows : Array Nat) (name : Name) : WM Bool := do
  let sh ← read
  let w ← get
  let mut made := #[name]
  let mut done : Std.HashSet Name := {}
  let mut stack : Array Nat := #[]
  while !made.isEmpty do
    let n := made.back!
    made := made.pop
    if done.contains n then continue
    done := done.insert n
    let some f := w.filled[n]? | continue
    for c in constantsIn [f.info.type, f.info.value] do
      if w.filled.contains c then made := made.push c
      else if let some r := sh.row[c]? then stack := stack.push r
  let mut seen := ByteArray.mk (Array.replicate sh.names.size 0)
  while !stack.isEmpty do
    let r := stack.back!
    stack := stack.pop
    if seen.get! r == 1 then continue
    seen := seen.set! r 1
    if rows.contains r then return true
    stack := stack ++ sh.raw[r]!
  return false

structure Theory where
  source : Name
  target : Name
  /-- Positions in the list of readable pairs, and whether the pair is read backwards. -/
  pairs : Array (Nat × Bool)

structure Outcome where
  theory : Theory
  entries : Nat
  attempts : Array (Name × String × String)
  holes : Array Hole
  filled : Array Filled

/-- The most frequent partner, if there is one and only one. -/
def best (counts : Std.HashMap Name Nat) : Option (Name × Nat) :=
  let most := counts.fold (init := 0) fun m _ n => max m n
  match counts.toList.filter (·.2 == most) with
  | [x] => some x
  | _ => none

/-- A pair of theorems counts once for each pair of constants. -/
def dictionary (readings : Array (Array (Name × Name))) : Std.HashMap Name Name := Id.run do
  let mut to : Std.HashMap Name (Std.HashMap Name Nat) := {}
  let mut from_ : Std.HashMap Name (Std.HashMap Name Nat) := {}
  for reading in readings do
    for (c, d) in reading do
      to := to.alter c fun m => some ((m.getD {}).alter d fun n => some (n.getD 0 + 1))
      from_ := from_.alter d fun m => some ((m.getD {}).alter c fun n => some (n.getD 0 + 1))
  let mut out : Std.HashMap Name Name := {}
  for (c, counts) in to.toList do
    if counts.size == 1 && counts.contains c then out := out.insert c c
    else if let some (d, n) := best counts then
      if n ≥ 2 && ((from_[d]?).bind best).any (·.1 == c) then out := out.insert c d
  return out

unsafe def explore (number : Nat) (theory : Theory) 
    (users : Array (Name × Array Name)) : WM Outcome := do
  let sh ← read
  let words := (← get).dictionary
  modify fun w => { w with dictionary := withTypes sh.ctx.env words }
  let map : Std.HashMap Name Image := words.fold (init := {}) fun m c d => m.insert c { name := d }
  let mut attempts := #[]
  let mut holes : Array Hole := #[]
  let mut seen : Std.HashSet H := {}
  for (c, constants) in users do
    if let some m := constants.find? (!words.contains ·) then
      attempts := attempts.push (c, "no entry", m.toString)
      continue
    if constants.all fun d => words[d]? == some d then
      attempts := attempts.push (c, "unchanged", "")
      continue
    let some (.thmInfo v) := sh.ctx.env.find? c | throw <| IO.userError s!"{c} is not a theorem"
    let [t] := arranged sh sh.ctx.env [v.type] | throw <| IO.userError s!"{c} has no statement"
    let ([type], [last]) := finished sh sh.ctx.env [((swap map t).run {}).1] | throw <| IO.userError s!"{c} has no translation"
    let key := statementKey last
    if let some r := sh.byStatement[key]? then
      attempts := attempts.push (c, "known", sh.names[r]!.toString)
      continue
    match ← ask sh.ctx.env (.defnDecl (statementDecl (`Consilean.Hole ++ .num .anonymous number) v.levelParams type)) with
    | .error e => attempts := attempts.push (c, "not a statement", e)
    | .ok _ =>
      attempts := attempts.push (c, "hole", key.hex)
      if !seen.contains key then
        seen := seen.insert key
        holes := holes.push { key, source := c, type, levelParams := v.levelParams }
  let mut out := #[]
  for hole in holes do
    let rows := match sh.wanted with
      | none => some #[]
      | some wanted => wanted[hole.key]?
    let some rows := rows | out := out.push hole; continue
    let verdict ← match ← image hole.source with
      | .error e => pure (.error e)
      | .ok i => match (← get).filled[i.name]? with
        -- The lookup by hypotheses in order is finer than the one that found the hole.
        | none => pure (.error s!"already there\t{i.name}")
        | some f =>
          let own := sh.rests[sh.row[hole.source]!]!
          let more := (List.range sh.axioms.size).find? fun b => f.rests.testBit b && !own.testBit b
          if let some b := more then pure (.error s!"another axiom\t{sh.axioms[b]!}")
          else if !rows.isEmpty then
            if ← leansOn rows i.name then pure (.error s!"rests on the hidden theorem\t{hole.source}") else pure (.ok i.name)
          else pure (.ok i.name)
    -- Reading aids must not change what later holes can use.
    let before ← get
    let shown ← if sh.wanted.isNone then shown? hole.source hole.type else pure none
    set before
    out := out.push { hole with verdict, shown }
  let w ← get
  return { theory, entries := words.size, attempts, holes := out, filled := w.order.map (w.filled[·]!) }

/-! ## The whole run -/

structure Fact where
  row : Nat
  apply : H
  statement : H
  constants : Array Name
  deriving Inhabited

structure Options where
  recipe : Recipe := {}
  table : System.FilePath := ""
  hide : Option System.FilePath := none
  threads : Nat := 4

def chunk : Nat := 500

/-- The axioms below every constant, as bits. -/
def axiomBits (env : Environment) (names : Array Name) (raw : Array (Array Nat)) : Array Name × Array Nat := Id.run do
  let axioms := names.filter fun n => env.find? n matches some (.axiomInfo _)
  let mut bits := Array.replicate names.size 0
  for h : i in [0:names.size] do
    if let some b := axioms.idxOf? names[i] then bits := bits.set! i (1 <<< b)
  -- 0: new. 1: open. 2: done. Types and their constructors mention each other, so a second
  -- pass over such a group is needed. Repeating until nothing changes covers it.
  let mut changed := true
  while changed do
    changed := false
    let mut state := ByteArray.mk (Array.replicate names.size 0)
    for root in [0:names.size] do
      let mut stack := #[root]
      while !stack.isEmpty do
        let r := stack.back!
        if state.get! r == 2 then
          stack := stack.pop
        else if state.get! r == 1 then
          stack := stack.pop
          state := state.set! r 2
          let now := raw[r]!.foldl (init := bits[r]!) fun m d => m ||| bits[d]!
          if now != bits[r]! then
            bits := bits.set! r now
            changed := true
        else
          state := state.set! r 1
          for d in raw[r]! do
            if state.get! d == 0 then stack := stack.push d
  return (axioms, bits)

/-- Rows of the listed theorems, of every theorem with one of their statements, and of the
auxiliary declarations made from those. -/
def hide (names : Array Name) (table : Table) (facts : Array Fact) (listed : Array Nat) : ByteArray := Id.run do
  let chosen := Std.HashSet.ofArray listed
  let keys : Std.HashSet H := facts.foldl (init := {}) fun s f => if chosen.contains f.row then s.insert f.statement else s
  let mut hidden := ByteArray.mk (Array.replicate names.size 0)
  let mut users : Std.HashSet Name := {}
  for f in facts do
    if keys.contains f.statement then
      hidden := hidden.set! f.row 1
      users := users.insert (privateToUserName names[f.row]!)
  for h : r in [0:names.size] do
    if table.auxiliary.get! r == 1 then
      let mut n := (privateToUserName names[r]).getPrefix
      while !n.isAnonymous do
        if users.contains n then
          hidden := hidden.set! r 1
          break
        n := n.getPrefix
  return hidden

/-- Constants of the original terms, proofs included. -/
unsafe def rawConstants (env : Environment) (ci : ConstantInfo) : Array Name :=
  constantsIn <| match ci with
    | .thmInfo v => [v.type, v.value]
    | .defnInfo v => [v.type, v.value]
    | .opaqueInfo v => [v.type, v.value]
    | .inductInfo v => v.type :: v.ctors.filterMap fun c => (env.find? c).map (·.type)
    | _ => [ci.type]

/-- For every constant, those in its original terms, as rows. -/
unsafe def allConstants (threads : Nat) (env : Environment) (names : Array Name) (row : Std.HashMap Name Nat) : IO (Array (Array Nat)) := do
  let found ← inParallel threads ((names.size + chunk - 1) / chunk) fun i => do
    let mut found : Array (Array Nat) := #[]
    for r in [i * chunk : min ((i + 1) * chunk) names.size] do
      let some ci := env.find? names[r]! | throw <| IO.userError s!"{names[r]!} is missing"
      found := found.push ((rawConstants env ci).filterMap (row[·]?))
    return found
  return found.flatten

unsafe def search (opts : Options) (out : String) (modules : List String) : IO Unit := do
  let begun ← IO.monoMsNow
  let say (s : String) : IO Unit := do IO.eprintln s!"{((← IO.monoMsNow) - begun) / 1000} s: {s}"
  let (env, names) ← load modules
  let ctx : Ctx := { env, recipe := opts.recipe }
  let table ← readTable opts.table names
  let orders := (← orderAll ctx names).orders
  let row : Std.HashMap Name Nat := Id.run do
    let mut m := Std.HashMap.emptyWithCapacity names.size
    for h : i in [0:names.size] do m := m.insert names[i] i
    return m
  let mut sh : Shared := { ctx, orders, inverse := orders.map fun _ (part, o) => (part, o.inverse), names, row, table }
  say s!"{names.size} constants"

  let pieces := (names.size + chunk - 1) / chunk
  let rowsOf (i : Nat) := (List.range chunk).map (i * chunk + ·) |>.filter (· < names.size)
  let start := sh
  let facts := (← inParallel opts.threads pieces fun i => do
    let mut found : Array Fact := #[]
    for r in rowsOf i do
      let some (.thmInfo v) := env.find? names[r]! | continue
      let [t] := arranged start env [v.type] | continue
      let constants := if table.auxiliary.get! r == 1 then #[] else constantsIn [t]
      found := found.push { row := r, apply := applyKey t, statement := statementKey t, constants }
    return found).flatten
  say s!"{facts.size} statements"
  let raw ← allConstants opts.threads env names row
  let (axioms, rests) := axiomBits env names raw
  say s!"{axioms.size} axioms"

  let mut hidden := ByteArray.mk (Array.replicate names.size 0)
  let mut wanted : Option (Std.HashMap H (Array Nat)) := none
  if let some path := opts.hide then
    let mut listed := #[]
    let byText : Std.HashMap String Nat := Id.run do
      let mut m := Std.HashMap.emptyWithCapacity names.size
      for h : i in [0:names.size] do m := m.insert names[i].toString i
      return m
    for line in ← IO.FS.lines path do
      if line.isEmpty then continue
      let some r := byText[line]? | throw <| IO.userError s!"unknown theorem {line}"
      if table.theorem_.get! r != 1 then throw <| IO.userError s!"{line} is not a theorem"
      listed := listed.push r
    hidden := hide names table facts listed
    let mut groups : Std.HashMap H (Array Nat) := {}
    let mut lines := #["name\tlisted\tstatement"]
    for f in facts do
      if hidden.get! f.row == 1 then
        let given := listed.contains f.row
        -- Auxiliary theorems of a hidden one are gone, but nobody looks for them.
        if table.auxiliary.get! f.row == 0 || given then groups := groups.alter f.statement fun a => some ((a.getD #[]).push f.row)
        lines := lines.push s!"{names[f.row]!}\t{if given then 1 else 0}\t{f.statement.hex}"
    -- A statement that only auxiliary theorems of a hidden one have is not wanted.
    wanted := some groups
    IO.FS.writeFile (out ++ ".hidden") ("\n".intercalate lines.toList ++ "\n")
    say s!"{lines.size - 1} hidden theorems"

  let mut byApply : Std.HashMap H Nat := {}
  let mut byStatement : Std.HashMap H Nat := {}
  for f in facts do
    if hidden.get! f.row == 0 then
      byApply := byApply.insertIfNew f.apply f.row
      byStatement := byStatement.insertIfNew f.statement f.row
  let mut members : Std.HashMap Nat (Array Nat) := {}
  for h : r in [0:names.size] do
    match env.find? names[r] with
    | some (.inductInfo _) | some (.defnInfo _) => members := members.alter table.shape[r]! fun a => some ((a.getD #[]).push r)
    | _ => pure ()
  sh := { sh with raw, axioms, rests, hidden, byApply, byStatement, members, wanted }

  -- Readable pairs.
  let visible := facts.filter fun f => table.auxiliary.get! f.row == 0 && hidden.get! f.row == 0
  let mut groups : Std.HashMap Nat (Array Fact) := {}
  for f in visible do groups := groups.alter table.shape[f.row]! fun a => some ((a.getD #[]).push f)
  let classes := ((groups.toArray.map (·.2)).filter (·.size ≥ 2)).qsort fun x y => x[0]!.row < y[0]!.row
  let readings := (← inParallel opts.threads classes.size fun i => do
    let some members := classes[i]? | return #[]
    let terms := members.map fun f => match env.find? names[f.row]! with
      | some ci => (arranged start env [ci.type]).head!
      | none => .sort .zero
    let mut found : Array (Nat × Nat × Array (Name × Name)) := #[]
    for x in [0:members.size] do
      for y in [x + 1:members.size] do
        if let some pairs := readPair terms[x]! terms[y]! then found := found.push (members[x]!.row, members[y]!.row, pairs)
    return found).flatten
  say s!"{classes.size} classes of theorems, {readings.size} readable pairs"

  let mut theories : Std.HashMap (Nat × Nat) (Array (Nat × Bool)) := {}
  for h : p in [0:readings.size] do
    let (_, _, pairs) := readings[p]
    let only (mine theirs : Array Name) := mine.filter fun c => isClassStructure env c && !theirs.contains c
    let (left, right) := (pairs.map (·.1), pairs.map (·.2))
    for c in only left right do
      for d in only right left do
        let (some k, some l) := (row[c]?, row[d]?) | continue
        if table.shape[k]! == table.shape[l]! then
          theories := theories.alter (k, l) fun a => some ((a.getD #[]).push (p, false))
          theories := theories.alter (l, k) fun a => some ((a.getD #[]).push (p, true))
  let kept := (theories.toArray.filter (·.2.size ≥ 5)).qsort fun x y => x.1.1 < y.1.1 || (x.1.1 == y.1.1 && x.1.2 < y.1.2)
  let mut users : Std.HashMap Name (Array (Name × Array Name)) := {}
  let sources : Std.HashSet Name := kept.foldl (init := {}) fun s x => s.insert names[x.1.1]!
  for f in visible do
    for c in f.constants do
      if sources.contains c then users := users.alter c fun a => some ((a.getD #[]).push (names[f.row]!, f.constants))
  say s!"{kept.size} theory pairs"

  let shared := sh
  let outcomes ← inParallel opts.threads kept.size fun i => do
    let some ((k, l), pairs) := kept[i]? | throw <| IO.userError "no such theory"
    let theory : Theory := { source := names[k]!, target := names[l]!, pairs }
    let given := pairs.map fun (p, back) =>
      let (_, _, words) := readings[p]!
      if back then words.map fun (c, d) => (d, c) else words
    let work : Work := {
      env, dictionary := dictionary given, prefix_ := `Consilean.Hole ++ .num .anonymous i
      neutral := ByteArray.mk (Array.replicate names.size 0) }
    let (outcome, _) ← (explore i theory ((users[theory.source]?).getD #[])).run shared |>.run work
    say s!"{theory.source} to {theory.target}: {outcome.holes.size} holes, {outcome.filled.size} proofs"
    return outcome

  let lines (head : String) (rows : Array String) := "\n".intercalate (head :: rows.toList) ++ "\n"
  IO.FS.writeFile (out ++ ".theories") <| lines "from\tto\tpairs\tentries\tsources\tholes\tfilled" <| outcomes.map fun o =>
    s!"{o.theory.source}\t{o.theory.target}\t{o.theory.pairs.size}\t{o.entries}\t{o.attempts.size}\t{o.holes.size}\t{(o.holes.filter (·.verdict.toBool)).size}"
  IO.FS.withFile (out ++ ".attempts") .write fun handle => do
    handle.putStrLn "source\tfrom\tto\toutcome\tdetail"
    for o in outcomes do
      for (c, outcome, detail) in o.attempts do
        handle.putStrLn s!"{c}\t{o.theory.source}\t{o.theory.target}\t{outcome}\t{oneLine detail}"
  let mut constants : Array ConstantInfo := #[]
  let mut rows := #[]
  for h : i in [0:outcomes.size] do
    let o := outcomes[i]
    constants := constants ++ o.filled.map (.thmInfo ·.info)
    for h : j in [0:o.holes.size] do
      let hole := o.holes[j]
      let name := `Consilean.Statement ++ .num (.num .anonymous i) j
      constants := constants.push (.defnInfo (statementDecl name hole.levelParams hole.type))
      if let some e := hole.shown then
        -- A statement that mentions a new proof cannot be read without it, so it is left out.
        if (constantsIn [e]).all env.contains then
          let name := `Consilean.Shown ++ .num (.num .anonymous i) j
          constants := constants.push (.defnInfo (statementDecl name hole.levelParams e))
      let (verdict, reason) := match hole.verdict with
        | .ok n => ("filled", s!"{n}\t")
        | .error e => ("open", e)
      rows := rows.push s!"{hole.key.hex}\t{hole.source}\t{o.theory.source}\t{o.theory.target}\t{name}\t{verdict}\t{oneLine reason}"
  IO.FS.writeFile (out ++ ".holes") (lines "statement\tsource\tfrom\tto\tname\tverdict\treason\tconstant" rows)
  saveModuleData (out ++ ".olean") `Holes
    { isModule := false, imports := #[], constNames := constants.map (·.name), constants, extraConstNames := #[], entries := #[] }
  say s!"{rows.size} holes, {outcomes.foldl (· + ·.filled.size) 0} proofs"
where
  /-- Reasons carry one tab, between the reason and the constant. -/
  oneLine (s : String) : String := s.map fun c => if c == '\n' then ' ' else c

/-! ## A second look at the proofs, from the files alone -/

/-- Gives every recorded declaration to the kernel, in an environment with nothing but the
library. Lists the axioms of every proof, and those that the source of a filled hole lacks. -/
unsafe def verify (threads : Nat) (out : String) (report : System.FilePath) (modules : List String) : IO Unit := do
  let (env, names) ← load modules
  let row : Std.HashMap Name Nat := Id.run do
    let mut m := Std.HashMap.emptyWithCapacity names.size
    for h : i in [0:names.size] do m := m.insert names[i] i
    return m
  let (axioms, rests) := axiomBits env names (← allConstants threads env names row)
  let bitsOf (made : Std.HashMap Name Nat) (n : Name) : Nat := match made[n]? with
    | some b => b
    | none => ((row[n]?).map (rests[·]!)).getD 0
  let mut sources : Std.HashMap String Nat := {}
  let byText : Std.HashMap String Nat := names.foldl (init := {}) fun m n => m.insert n.toString (bitsOf {} n)
  for line in (← IO.FS.lines (out ++ ".holes")).toList.drop 1 do
    let [_, source, _, _, _, verdict, name, _] := line.splitOn "\t" | throw <| IO.userError s!"bad row {line}"
    if verdict != "filled" then continue
    let some b := byText[source]? | throw <| IO.userError s!"unknown theorem {source}"
    sources := sources.insert name b
  let (data, _) ← readModuleData (out ++ ".olean")
  let mut env := env
  let mut made : Std.HashMap Name Nat := {}
  let mut rows := #[]
  let show_ (bits : Nat) : String := " ".intercalate <| (List.range axioms.size).filterMap fun b =>
    if bits.testBit b then some axioms[b]!.toString else none
  for ci in data.constants do
    let decl ← match ci with
      | .thmInfo v => pure (Declaration.thmDecl v)
      | .defnInfo v => pure (.defnDecl v)
      | _ => throw <| IO.userError s!"{ci.name} is neither a theorem nor a definition"
    match ← ask env decl with
    | .error e => rows := rows.push s!"{ci.name}\t{e}\t\t"
    | .ok next =>
      env := next
      let bits := (rawConstants env ci).foldl (init := 0) fun m c => m ||| bitsOf made c
      made := made.insert ci.name bits
      let extra := match sources[ci.name.toString]? with
        | some own => (List.range axioms.size).foldl (init := 0) fun m b => if bits.testBit b && !own.testBit b then m ||| (1 <<< b) else m
        | none => 0
      rows := rows.push s!"{ci.name}\taccepted\t{show_ bits}\t{show_ extra}"
  IO.FS.writeFile report ("\n".intercalate ("name\tverdict\taxioms\textra" :: rows.toList) ++ "\n")

/-! ## Two versions of the library -/

/-! One version of Lean refuses the data files of another, so statements travel as text. Every
line adds one name, level, term or statement, and refers to earlier ones by number. -/

unsafe structure Writer where
  handle : IO.FS.Handle
  names : Std.HashMap Name Nat := {}
  levels : Std.HashMap Level Nat := {}
  terms : Std.HashMap Ptr Nat := {}
  buffer : String := ""

unsafe abbrev WriteM := StateT Writer IO

unsafe def emit (line : String) : WriteM Unit := do
  modify fun w => { w with buffer := (w.buffer ++ line).push '\n' }
  if (← get).buffer.utf8ByteSize > 1000000 then
    let w ← get
    w.handle.putStr w.buffer
    set { w with buffer := "" }

unsafe def nameId (n : Name) : WriteM Nat := do
  if let some i := (← get).names[n]? then return i
  match n with
  | .anonymous => emit "n"
  | .str p s => let p ← nameId p; emit s!"n {p} s {s}"
  | .num p k => let p ← nameId p; emit s!"n {p} k {k}"
  let i := (← get).names.size
  modify fun w => { w with names := w.names.insert n i }
  return i

unsafe def levelId (l : Level) : WriteM Nat := do
  if let some i := (← get).levels[l]? then return i
  match l with
  | .zero => emit "l z"
  | .succ a => let a ← levelId a; emit s!"l s {a}"
  | .max a b => let a ← levelId a; let b ← levelId b; emit s!"l m {a} {b}"
  | .imax a b => let a ← levelId a; let b ← levelId b; emit s!"l i {a} {b}"
  | .param n => let n ← nameId n; emit s!"l p {n}"
  | .mvar _ => throw <| IO.userError "a level has a metavariable"
  let i := (← get).levels.size
  modify fun w => { w with levels := w.levels.insert l i }
  return i

/-- Characters of a string literal as numbers, so that no line can break. -/
def codes (s : String) : String := " ".intercalate (s.toList.map fun c => toString c.toNat)

unsafe def termId (e : Expr) : WriteM Nat := do
  if let some i := (← get).terms[(⟨e⟩ : Ptr)]? then return i
  match e with
  | .bvar i => emit s!"e b {i}"
  | .sort l => let l ← levelId l; emit s!"e s {l}"
  | .const n us =>
    let n ← nameId n
    let us ← us.mapM levelId
    emit (" ".intercalate ("e" :: "c" :: toString n :: us.map toString))
  | .app f x => let f ← termId f; let x ← termId x; emit s!"e a {f} {x}"
  | .lam n t b _ => let n ← nameId n; let t ← termId t; let b ← termId b; emit s!"e l {n} {t} {b}"
  | .forallE n t b _ => let n ← nameId n; let t ← termId t; let b ← termId b; emit s!"e p {n} {t} {b}"
  | .letE n t v b have_ => let n ← nameId n; let t ← termId t; let v ← termId v; let b ← termId b; emit s!"e t {n} {t} {v} {b} {if have_ then 1 else 0}"
  -- The rules look at the head of an application, so an annotation there keeps its place.
  | .mdata _ b => let b ← termId b; emit s!"e m {b}"
  | .lit (.natVal k) => emit s!"e n {k}"
  | .lit (.strVal s) => emit s!"e r {codes s}"
  | .proj n i b => let n ← nameId n; let b ← termId b; emit s!"e j {n} {i} {b}"
  | _ => throw <| IO.userError "a statement is not closed"
  let i := (← get).terms.size
  modify fun w => { w with terms := w.terms.insert ⟨e⟩ i }
  return i

unsafe def writeStatements (out : System.FilePath) (statements : Array (Name × List Name × Expr)) : IO Unit :=
  IO.FS.withFile out .write fun handle => do
    let write : WriteM Unit := do
      for (name, levels, e) in statements do
        let name ← nameId name
        let levels ← levels.mapM nameId
        let e ← termId e
        emit (" ".intercalate ("d" :: toString name :: toString e :: levels.map toString))
    let (_, w) ← write.run { handle }
    w.handle.putStr w.buffer

def readStatements (path : System.FilePath) : IO (Array (Name × List Name × Expr)) := do
  let handle ← IO.FS.Handle.mk path .read
  let mut names : Array Name := #[]
  let mut levels : Array Level := #[]
  let mut terms : Array Expr := #[]
  let mut out := #[]
  repeat
    let line ← handle.getLine
    if line.isEmpty then break
    let cells := ((line.dropEnd 1).toString).splitOn " "
    let bad : IO.Error := .userError s!"bad line {line}"
    let name (s : String) : Name := names[s.toNat!]!
    let level (s : String) : Level := levels[s.toNat!]!
    let term (s : String) : Expr := terms[s.toNat!]!
    match cells with
    | ["n", ""] | ["n"] => names := names.push .anonymous
    | "n" :: p :: "s" :: rest => names := names.push (.str (name p) (" ".intercalate rest))
    | ["n", p, "k", k] => names := names.push (.num (name p) k.toNat!)
    | ["l", "z"] => levels := levels.push .zero
    | ["l", "s", a] => levels := levels.push (.succ (level a))
    | ["l", "m", a, b] => levels := levels.push (.max (level a) (level b))
    | ["l", "i", a, b] => levels := levels.push (.imax (level a) (level b))
    | ["l", "p", n] => levels := levels.push (.param (name n))
    | ["e", "b", i] => terms := terms.push (.bvar i.toNat!)
    | ["e", "s", l] => terms := terms.push (.sort (level l))
    | "e" :: "c" :: n :: us => terms := terms.push (.const (name n) (us.map level))
    | ["e", "a", f, x] => terms := terms.push (.app (term f) (term x))
    | ["e", "l", n, t, b] => terms := terms.push (.lam (name n) (term t) (term b) .default)
    | ["e", "p", n, t, b] => terms := terms.push (.forallE (name n) (term t) (term b) .default)
    | ["e", "t", n, t, v, b, h] => terms := terms.push (.letE (name n) (term t) (term v) (term b) (h == "1"))
    | ["e", "m", b] => terms := terms.push (.mdata {} (term b))
    | ["e", "n", k] => terms := terms.push (.lit (.natVal k.toNat!))
    | "e" :: "r" :: cs => terms := terms.push (.lit (.strVal (String.ofList ((cs.filter (· != "")).map fun c => Char.ofNat c.toNat!))))
    | ["e", "j", n, i, b] => terms := terms.push (.proj (name n) i.toNat! (term b))
    | "d" :: n :: e :: us => out := out.push (name n, us.map name, term e)
    | _ => throw bad
  return out

/-- Writes the statement of every theorem that is not auxiliary. -/
unsafe def exportStatements (table : System.FilePath) (out : System.FilePath) (modules : List String) : IO Unit := do
  let (env, names) ← load modules
  let table ← readTable table names
  let mut statements := #[]
  for h : r in [0:names.size] do
    if table.auxiliary.get! r == 1 then continue
    if let some (.thmInfo v) := env.find? names[r] then statements := statements.push (v.name, v.levelParams, v.type)
  writeStatements out statements
  IO.eprintln s!"{statements.size} statements"

/-- Writes the statements of the holes in a file that `search` made. -/
unsafe def exportHoles (file out : System.FilePath) : IO Unit := do
  let (data, _) ← readModuleData file
  writeStatements out <| data.constants.filterMap fun
    | .defnInfo v => some (v.name, v.levelParams, v.value)
    | _ => none

/-- The first constant that this library does not have with as many universe parameters. -/
partial def missing? (env : Environment) (e : Expr) : Option Name :=
  (e.find? fun e => match e with
    | .const n us => match env.find? n with
      | some ci => ci.levelParams.length != us.length
      | none => true
    | .proj n .. => !env.contains n
    | _ => false).map fun e => match e with
      | .const n _ | .proj n .. => n
      | _ => .anonymous

/-- Compares statements from an older version with every theorem of this one. A statement is read
in this library, so that both sides go through the same rules. `older` lists the constants of the
older version. Writes `<out>.old`, the statements given, and `<out>.new`, the theorems here. -/
unsafe def compareVersions (opts : Options) (older : System.FilePath) (out : String) (files modules : List String) : IO Unit := do
  let (env, names) ← load modules
  let ctx : Ctx := { env, recipe := opts.recipe }
  let table ← readTable opts.table names
  let orders := (← orderAll ctx names).orders
  let mut known : Std.HashSet String := {}
  for line in ← IO.FS.lines older do known := known.insert ((line.splitOn "\t").head!)
  let sh : Shared := { ctx, orders, inverse := {}, names, row := {}, table }
  let theorems := (Array.range names.size).filter fun r => table.auxiliary.get! r == 0 && env.find? names[r]! matches some (.thmInfo _)
  let knownHere := known
  let here := (← inParallel opts.threads ((theorems.size + chunk - 1) / chunk) fun i => do
    let mut rows : Array (String × String) := #[]
    for r in theorems.extract (i * chunk) ((i + 1) * chunk) do
      let some ci := env.find? names[r]! | continue
      let [t] := arranged sh env [ci.type] | continue
      let fresh := ((constantsIn [ci.type]).find? fun c => !knownHere.contains c.toString).map (·.toString)
      rows := rows.push ((statementKey t).hex, s!"{names[r]!}\t{(statementKey t).hex}\t{fresh.getD ""}")
    return rows).flatten
  IO.FS.writeFile (out ++ ".new") ("\n".intercalate ("name\tstatement\tunknown" :: (here.map (·.2)).toList) ++ "\n")
  let mut byKey : Std.HashMap String String := {}
  for (key, row) in here do byKey := byKey.insertIfNew key ((row.splitOn "\t").head!)
  let found := byKey
  let statements := (← files.toArray.mapM fun file => readStatements ⟨file⟩).flatten
  let rows := (← inParallel opts.threads ((statements.size + chunk - 1) / chunk) fun i => do
    let mut rows : Array String := #[]
    for (name, _, e) in statements.extract (i * chunk) ((i + 1) * chunk) do
      if let some c := missing? env e then
        rows := rows.push s!"{name}\tmissing constant\t\t{c}"
        continue
      let [t] := arranged sh env [e] | continue
      let key := (statementKey t).hex
      rows := rows.push <| match found[key]? with
        | some n => s!"{name}\tthere\t{key}\t{n}"
        | none => s!"{name}\tnot there\t{key}\t"
    return rows).flatten
  IO.FS.writeFile (out ++ ".old") ("\n".intercalate ("name\toutcome\tstatement\tdetail" :: rows.toList) ++ "\n")
  IO.eprintln s!"{here.size} theorems, {rows.size} statements"

unsafe def cli (args : List String) : IO UInt32 := do
  match args with
  | "--verify" :: threads :: out :: report :: m :: ms =>
    verify threads.toNat! out report (m :: ms)
    return 0
  | "--export" :: table :: out :: m :: ms =>
    exportStatements table out (m :: ms)
    return 0
  | ["--export-holes", file, out] =>
    exportHoles file out
    return 0
  | "--compare" :: recipe :: table :: older :: threads :: out :: files :: m :: ms =>
    let recipe ← match Recipe.parse (← IO.FS.readFile recipe) with
      | .ok recipe => pure recipe
      | .error e => throw <| IO.userError e
    compareVersions { recipe, table, threads := threads.toNat! } older out (files.splitOn ",") (m :: ms)
    return 0
  | _ => go {} args
where
  go (opts : Options) : List String → IO UInt32
    | "--recipe" :: file :: rest => do match Recipe.parse (← IO.FS.readFile file) with
      | .ok recipe => go { opts with recipe } rest
      | .error e => throw <| IO.userError s!"{file}: {e}"
    | "--table" :: file :: rest => go { opts with table := file } rest
    | "--hide" :: file :: rest => go { opts with hide := some file } rest
    | "--threads" :: n :: rest => go { opts with threads := n.toNat! } rest
    | out :: m :: ms => do
      search opts out (m :: ms)
      return 0
    | _ => do
      IO.eprintln "usage: holes --recipe <file> --table <hashes.tsv> [--hide <names.txt>] [--threads <n>] <out> <module> [<module> ...]"
      return 2

end Consilean.Holes

unsafe def main (args : List String) : IO UInt32 := Consilean.Holes.cli args
