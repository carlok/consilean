import AnonymousHash

/-!
# Holes between theories

    holes --recipe <file> --table <hashes.tsv> [--hide <names.txt>] [--key <key.tsv> [--extras <extras.tsv>]] [--threads <n>] <out> <module> [<module> ...]
    holes --recipe <file> --table <hashes.tsv> --key <key.tsv> [--extras <extras.tsv>] [--threads <n>] --learn <out> <module> [<module> ...]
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
  /-- For each new argument position the old one, from 0. Only a given dictionary moves arguments. -/
  order : Array Nat := #[]
  /-- The same for the arguments of some arguments, by old position. They move first. -/
  inner : Array (Nat × Array Nat) := #[]
  deriving Inhabited

/-- How many arguments an image needs to see. -/
def Image.needs (i : Image) : Nat := i.inner.foldl (fun m (k, _) => max m (k + 1)) i.order.size

/-- Whether a constant goes to itself with everything in place. -/
def Image.isSame (i : Image) (c : Name) : Bool :=
  i.name == c && i.order.isEmpty && i.inner.isEmpty && i.levels.isNone && i.value.isNone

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

/-! ## A dictionary that is given

An entry can move arguments, so a constant is translated together with them. One that speaks
of fixed types only, such as `ℕ`, stays. -/

/-- Which of the first arguments of a constant are types, or families of types. -/
def typePositions (env : Environment) (c : Name) (count : Nat) : Array Bool :=
  match env.find? c with
  | some ci => go ci.type count #[]
  | none => #[]
where
  go (type : Expr) (left : Nat) (found : Array Bool) : Array Bool :=
    match left, type with
    | left + 1, .forallE _ t b _ => go b left (found.push (family t))
    | _, _ => found
  family : Expr → Bool
    | .forallE _ _ b _ => family b
    | .sort _ => true
    | _ => false

/-- What a given dictionary says besides the images. -/
structure Words where
  /-- Constants with an entry, and those that it changes. -/
  has : Std.HashSet Name := {}
  moved : Std.HashSet Name := {}
  /-- Types that are never translated, and constant types that always are. -/
  fixed : Std.HashSet Name := {}
  free : Std.HashSet Name := {}
  /-- The argument that says whether a constant is translated. None when it always is. -/
  argument : Std.HashMap Name (Option Nat) := {}
  deriving Inhabited

/-- Whether operations on a type are left alone, as `shouldTranslate` of Mathlib decides it: the
type is `Prop`, or marked as fixed, or a constant without an entry such as `ℕ`, or the argument
that counts is such a type. -/
partial def isFixedType (words : Words) (e : Expr) : Bool :=
  match e with
  | .sort l => l.isZero
  | .lam _ _ b _ | .forallE _ _ b _ | .letE _ _ _ b _ | .mdata _ b | .proj _ _ b => isFixedType words b
  | .const n _ => words.fixed.contains n || !(words.has.contains n || words.free.contains n)
  | .app .. =>
    match e.getAppFn with
    | .const n _ => words.fixed.contains n ||
      match (words.argument[n]?).getD (some 0) with
      | none => false
      | some k => (e.getAppArgs[k]?).any (isFixedType words)
    | f => !f.isApp && isFixedType words f
  | _ => false

/-- Whether a constant stays because it speaks of a fixed type. When the dictionary does not say
which argument counts, all types among the arguments must be fixed, and there must be one. -/
def isFixed (env : Environment) (words : Words) (c : Name) (args : Array Expr) : Bool := Id.run do
  if let some place := words.argument[c]? then
    return (place.bind (args[·]?)).any (isFixedType words)
  let types := typePositions env c args.size
  let mut any := false
  for h : i in [0:args.size] do
    if types[i]?.getD false then
      any := true
      if !isFixedType words args[i] then return false
  return any

/-- One more argument for a constant, under a binder. -/
def expandedOnce (env : Environment) (c : Name) (us : List Level) (args : Array Expr) : Option Expr := do
  let ci ← env.find? c
  let mut type := ci.type.instantiateLevelParams ci.levelParams us
  for a in args do
    let .forallE _ _ b _ := type | none
    type := b.instantiate1 a
  let .forallE n t _ i := type | none
  return .lam n t (.app ((mkAppN (.const c us) args).liftLooseBVars 0 1) (.bvar 0)) i

/-- A function with its first variables in another order. `type` is its type, for when it is not
written as a function. Bound variables of the context may occur in both. -/
def reorderedFunction (order : Array Nat) (type a : Expr) : Option Expr := do
  let n := order.size
  let rec domains (k : Nat) (e : Expr) (out : Array Expr) : Option (Array Expr) :=
    match k, e with
    | 0, _ => some out
    | k + 1, .forallE _ t b _ | k + 1, .lam _ t b _ => domains k b (out.push t)
    | k + 1, .mdata _ b => domains (k + 1) b out
    | _, _ => none
  let types ← domains n a #[] <|> domains n type #[]
  let place (old : Nat) : Nat := (order.idxOf? old).getD 0
  let mut binders := #[]
  for k in [0:n] do
    let old := order[k]!
    let t := types[old]!
    -- A type can mention the variables that come before it, and only those.
    if (List.range old).any fun j => place j ≥ k && t.hasLooseBVar (old - 1 - j) then none
    let before := (Array.range old).map fun j => if place j < k then Expr.bvar (k - 1 - place j) else .bvar 0
    binders := binders.push ((t.liftLooseBVars old k).instantiateRev before)
  let body := ((a.liftLooseBVars 0 n).beta ((Array.range n).map fun j => .bvar (n - 1 - place j)))
  return binders.foldr (init := body) fun t b => .lam `x t b .default

/-- The arguments of a constant after the arguments of some of them have moved. -/
def withInner (env : Environment) (c : Name) (us : List Level) (inner : Array (Nat × Array Nat)) (args : Array Expr) : Array Expr := Id.run do
  let some ci := env.find? c | return args
  let mut type := ci.type.instantiateLevelParams ci.levelParams us
  let mut out := #[]
  for h : i in [0:args.size] do
    let .forallE _ t b _ := type | return out ++ args.extract i args.size
    type := b.instantiate1 args[i]
    let moved := (inner.find? (·.1 == i)).bind fun (_, order) => reorderedFunction order t args[i]
    out := out.push (moved.getD args[i])
  return out

unsafe def turn (env : Environment) (words : Words) (f : Std.HashMap Name Image) (e : Expr) : StateM (Std.HashMap Ptr Expr) Expr := do
  match e with
  | .sort _ | .bvar _ | .lit _ | .fvar _ | .mvar _ => return e
  | .mdata _ b => turn env words f b
  | _ =>
    if let some r := (← get)[AnonymousHash.Ptr.mk e]? then return r
    let r ← match e with
      | .app .. | .const .. => do
        let (fn, args) := (e.getAppFn, e.getAppArgs)
        match fn with
        | .const n us =>
          match f[n]? with
          | none => pure <| mkAppN fn (← args.mapM (turn env words f))
          | some i =>
            if isFixed env words n args then pure <| mkAppN fn (← args.mapM (turn env words f))
            else if args.size < i.needs then
              match expandedOnce env n us args with
              | some e => turn env words f e
              | none => pure e
            else
              let args := if i.inner.isEmpty then args else withInner env n us i.inner args
              let args ← args.mapM (turn env words f)
              let args := i.order.map (args[·]!) ++ args.extract i.order.size args.size
              let us := match i.levels with
                | none => us
                | some ls => (ls.map fun p => (p.bind (us[·]?)).getD .zero).toList
              match i.value with
              | some (ps, v) => pure <| (v.instantiateLevelParams ps us).beta args
              | none => pure <| mkAppN (.const i.name us) args
        | _ => pure <| mkAppN (← turn env words f fn) (← args.mapM (turn env words f))
      | .lam _ t b _ => pure <| e.updateLambdaE! (← turn env words f t) (← turn env words f b)
      | .forallE _ t b _ => pure <| e.updateForallE! (← turn env words f t) (← turn env words f b)
      | .letE _ t v b _ => pure <| e.updateLetE! (← turn env words f t) (← turn env words f v) (← turn env words f b)
      | .proj c i x => pure <| .proj ((f[c]?.map (·.name)).getD c) i (← turn env words f x)
      | _ => pure e
    modify (·.insert ⟨e⟩ r)
    return r

/-- The constants that `turn` would translate. -/
unsafe def turnedIn (env : Environment) (words : Words) (es : List Expr) : Array Name :=
  ((es.forM go).run ({}, {}, #[])).2.2.2
where
  add (n : Name) : StateM (Std.HashMap Ptr Unit × Std.HashSet Name × Array Name) Unit :=
    modify fun (s, seen, out) => if seen.contains n then (s, seen, out) else (s, seen.insert n, out.push n)
  go (e : Expr) : StateM (Std.HashMap Ptr Unit × Std.HashSet Name × Array Name) Unit := do
    match e with
    | .sort _ | .bvar _ | .lit _ | .fvar _ | .mvar _ => return
    | .const n _ => add n
    | .mdata _ b => go b
    | _ =>
      if (← get).1.contains ⟨e⟩ then return
      modify fun (s, r) => (s.insert ⟨e⟩ (), r)
      match e with
      | .app .. =>
        let (fn, args) := (e.getAppFn, e.getAppArgs)
        match fn with
        | .const n _ => if !isFixed env words n args then add n
        | _ => go fn
        args.forM go
      | .lam _ t b _ | .forallE _ t b _ => go t; go b
      | .letE _ t v b _ => go t; go v; go b
      | .proj c _ b => add c; go b
      | _ => return

/-- A statement taken apart: its variables, their types, and the conclusion. -/
partial def telescope (tag : Name) (e : Expr) (vars types : Array Expr := #[]) : Array Expr × Array Expr × Expr :=
  match e with
  | .mdata _ b => telescope tag b vars types
  | .forallE _ t b _ => telescope tag b (vars.push (.fvar ⟨tag.num vars.size⟩)) (types.push (t.instantiateRev vars))
  | _ => (vars, types, e.instantiateRev vars)

/-- Equal for statements that differ in the order or the names of their variables. Others can be
equal too, so a match is needed as well. -/
unsafe def signature (e : Expr) : H :=
  let (types, last) := go (((bare true e).run {}).1) #[]
  let one (e : Expr) : H := (hashTerms ⟨[], [], {}, true⟩ Tag.thm [e]).h
  let sorted := (types.map one).qsort fun x y => x.a < y.a || (x.a == y.a && x.b < y.b)
  (sorted.foldl (init := (start Tag.thm).add (one last)) fun h t => h.add t).done
where
  any : Expr := .const `Consilean.Variable []
  go (e : Expr) (types : Array Expr) : Array Expr × Expr :=
    match e with
    | .forallE _ t b _ => go b (types.push (t.instantiate (Array.replicate types.size any)))
    | _ => (types, e.instantiate (Array.replicate types.size any))

structure Fit where
  vars : Std.HashMap Name Expr := {}
  levels : Std.HashMap Name Level := {}
  steps : Nat := 0

def fitLevel (p t : Level) : StateM Fit Bool := do
  match p, t with
  | .param n, _ => match (← get).levels[n]? with
    | some l => return l.isEquiv t
    | none => modify fun s => { s with levels := s.levels.insert n t }; return true
  | .succ a, .succ b => fitLevel a b
  | .max a b, .max c d | .imax a b, .imax c d => fitLevel a c <&&> fitLevel b d
  | _, _ => return p.isEquiv t

/-- Matches a pattern, whose variables are free, against a term. -/
partial def fit (p t : Expr) : StateM Fit Bool := do
  if (← get).steps > 20000 then return false
  modify fun s => { s with steps := s.steps + 1 }
  if !p.hasFVar && !p.hasLevelParam then return p == t
  match p, t with
  | .fvar x, _ => match (← get).vars[x.name]? with
    | some a => return a == t
    | none =>
      if t.hasLooseBVars then return false
      modify fun s => { s with vars := s.vars.insert x.name t }
      return true
  | .app f x, .app g y => fit f g <&&> fit x y
  | .const c us, .const d vs =>
    if c != d || us.length != vs.length then return false
    for (u, v) in us.zip vs do if !(← fitLevel u v) then return false
    return true
  | .sort u, .sort v => fitLevel u v
  | .lam _ t b _, .lam _ u c _ | .forallE _ t b _, .forallE _ u c _ => fit t u <&&> fit b c
  | .letE _ t v b _, .letE _ u w c _ => fit t u <&&> fit v w <&&> fit b c
  | .proj c i x, .proj d j y => if c == d && i == j then fit x y else return false
  | _, _ => return false

/-- For every variable of `type` the one of `target` that it stands for, when the two differ in the
order of their variables only, and what becomes of the levels. Both can mention `known` variables. -/
def matched (target type : Expr) (known : Array Expr := #[]) : Option (Array Nat × Std.HashMap Name Level) := do
  let (xs, given, goal) := telescope `x target
  let (ys, wanted, conclusion) := telescope `y type
  guard (xs.size == ys.size)
  let place (a : Expr) : Option Nat := xs.findIdx? (· == a)
  let work : StateM Fit Bool := do
    if !(← fit conclusion goal) then return false
    -- The types of variables that are placed can place others, and the rest are tried in turn.
    for _ in [0:2] do
      for h : j in [0:ys.size] do
        if let some a := (← get).vars[ys[j].fvarId!.name]? then
          let some i := place a | return false
          if !(← fit wanted[j]! given[i]!) then return false
      for h : j in [0:ys.size] do
        if (← get).vars.contains ys[j].fvarId!.name then continue
        let mut done := false
        for h : i in [0:xs.size] do
          let before ← get
          if before.vars.fold (init := false) fun m _ a => m || a == xs[i] then continue
          if ← (do return (← fit wanted[j]! given[i]!) && (← fit ys[j] xs[i])) then
            done := true
            break
          set { before with steps := (← get).steps }
        if !done then return false
    return true
  let (ok, found) := work.run { vars := known.foldl (init := {}) fun m x => m.insert x.fvarId!.name x }
  guard ok
  let places ← ys.mapM fun y => (found.vars[y.fvarId!.name]?).bind place
  guard (places.toList.eraseDups.length == ys.size)
  return (places, found.levels)

/-- A proof of `target` from a theorem with the same hypotheses in another order, if it is one. -/
def reorderedProof (target : Expr) (name : Name) (levelParams : List Name) (type : Expr) : Option Expr := do
  let (places, levels) ← matched target type
  let (xs, given, _) := telescope `x target
  let body := (mkAppN (.const name (levelParams.map fun n => (levels[n]?).getD .zero)) (places.map (xs[·]!))).abstract xs
  return (List.range xs.size).foldr (init := body) fun i b => .lam `x ((given[i]!).abstractRange i xs) b .default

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
  /-- The given dictionary, if there is one. An entry without an image cannot be used. -/
  key : Option (Std.HashMap Name (Option Image)) := none
  words : Words := {}
  /-- With a key, the visible theorems by signature. -/
  bySignature : Std.HashMap H (Array Nat) := {}

/-- Puts images in place of constants. -/
unsafe def Shared.put (sh : Shared) (f : Std.HashMap Name Image) (e : Expr) : StateM (Std.HashMap Ptr Expr) Expr :=
  if sh.key.isSome then turn sh.ctx.env sh.words f e else swap f e

unsafe def Shared.constantsOf (sh : Shared) (es : List Expr) : Array Name :=
  if sh.key.isSome then turnedIn sh.ctx.env sh.words es else constantsIn es

def Shared.isHidden (sh : Shared) (n : Name) : Bool :=
  match sh.row[n]? with
  | some r => sh.hidden.get! r == 1
  | none => false

/-- Terms after the definitional rules. Over the step limit, the original terms. -/
def settled (ctx : Ctx) (es : List Expr) : List Expr :=
  ((rewriteTerms ctx {} es).1).getD (((rewriteTerms { ctx with recipe := {} } {} es).1).getD es)

/-- The literals `1` and `0` as `One.one` and `Zero.zero`. A literal has no image. -/
def literals (e : Expr) : Expr :=
  e.replace fun e => match e.getAppFnArgs with
    | (``OfNat.ofNat, #[_, _, inst]) => match inst.getAppFnArgs, inst.getAppFn with
      | (``One.toOfNat1, #[α, i]), .const _ us => some (mkApp2 (.const ``One.one us) α i)
      | (``Zero.toOfNat0, #[α, i]), .const _ us => some (mkApp2 (.const ``Zero.zero us) α i)
      | _, _ => none
    | _ => none

/-- Terms after all rules. -/
unsafe def arranged (sh : Shared) (env : Environment) (es : List Expr) : List Expr :=
  arrangeTerms env sh.orders (settled { sh.ctx with env } es)

/-- What is translated. A given dictionary speaks of terms as they were written. -/
unsafe def Shared.source (sh : Shared) (es : List Expr) : List Expr :=
  if sh.key.isSome then es.map literals else arranged sh sh.ctx.env es

/-- Translated terms with the library's own argument order, after the definitional rules
once more, and the same terms after rule O. -/
unsafe def finished (sh : Shared) (env : Environment) (es : List Expr) : List Expr × List Expr := Id.run do
  if sh.key.isSome then return (es, settled { sh.ctx with env } es)
  let es := settled { sh.ctx with env } (arrangeTerms env sh.inverse es)
  return (es, arrangeTerms env sh.orders es)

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
def ask (env : Environment) (decl : Declaration) (limit : USize := heartbeats) : IO (Except String Environment) := do
  IO.setNumHeartbeats 0
  let answer ← IO.lazyPure fun _ => env.addDeclCore limit 0 decl none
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

/-- With a given dictionary, a visible theorem with this statement up to the order of its
variables, and the proof from it. At most 50 candidates are tried. -/
unsafe def reordered? (sh : Shared) (type : Expr) : Option (Name × Expr) := do
  guard sh.key.isSome
  for r in ((sh.bySignature[signature type]?).getD #[]).extract 0 50 do
    let d := sh.names[r]!
    if let some (.thmInfo w) := sh.ctx.env.find? d then
      let [there] := settled sh.ctx [w.type] | continue
      if let some proof := reorderedProof type d w.levelParams there then return (d, proof)
  none

mutual

/-- What a constant of a proof becomes. -/
unsafe def image (c : Name) : WM (Except String Image) := do
  if let some r := (← get).images[c]? then return r
  let r ← findImage c
  modify fun w => { w with images := w.images.insert c r }
  return r

unsafe def findImage (c : Name) : WM (Except String Image) := do
  let sh ← read
  if let some key := sh.key then return ← keyedImage key c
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

/-- The same with a given dictionary. A constant without an entry stays if its type, translated,
is its type again. Otherwise a definition is taken apart. -/
unsafe def keyedImage (key : Std.HashMap Name (Option Image)) (c : Name) : WM (Except String Image) := do
  let sh ← read
  let some r := sh.row[c]? | return stop "unknown" c
  let some ci := sh.ctx.env.find? c | return stop "unknown" c
  if let some entry := key[c]? then
    let some i := entry | return stop "moves arguments too deep" c
    if !sh.isHidden i.name then return .ok i
    match ci with
    | .defnInfo v => return ← if sh.table.auxiliary.get! r == 1 then unfolded c v else return stop "hidden" i.name
    | _ => return stop "hidden" i.name
  if !sh.isHidden c then
    if ← keepsType ci then return .ok { name := c }
  let part ← roleOf sh.ctx.env c ci
  let asPart : WM (Except String Image) := match part with
    | .part block tag i j => partImage c block tag i j
    | _ => return stop "no counterpart" c
  match ci with
  | .thmInfo v => match ← theoremImage c v with
    | .ok i => return .ok i
    | .error e => match ← asPart with
      | .ok i => return .ok i
      | .error _ => return .error e
  | .defnInfo v => match ← asPart with
    | .ok i => return .ok i
    | .error _ => unfolded c v
  | _ => asPart

/-- Whether a given dictionary leaves the type of a constant as it is. -/
unsafe def keepsType (ci : ConstantInfo) : WM Bool := do
  let sh ← read
  let t := literals ci.type
  match ← imagesOf [t] with
  | .error _ => return false
  | .ok map =>
    if map.fold (init := true) fun ok c i => ok && i.isSame c then return true
    let after := ((sh.put map t).run {}).1
    let code (es : List Expr) : H := namedHash ci.levelParams (es.map fun e => ((bare false e).run {}).1)
    return code [t] == code [after] || code (settled sh.ctx [t]) == code (settled sh.ctx [after])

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
    -- A given dictionary moves arguments, which changes the hash. The kernel still decides.
    if (sh.key.isNone && sh.table.shape[x]! != sh.table.shape[y]!) || sh.isHidden d then return stop "no counterpart" c
    return .ok { name := d }

/-- The translated value of an auxiliary definition, to stand in its place. -/
unsafe def unfolded (c : Name) (v : DefinitionVal) : WM (Except String Image) := do
  let sh ← read
  if v.safety != .safe then return stop "no counterpart" c
  let [value] := sh.source [v.value] | return stop "unknown" c
  match ← imagesOf [value] with
  | .error e => return .error e
  | .ok map => return .ok { name := c, value := some (v.levelParams, ((sh.put map value).run {}).1) }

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
  let all := (sh.constantsOf es).filter (!except_.contains ·)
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
  let [t] := sh.source [v.type] | return stop "unknown" c
  match ← imagesOf [t] with
  | .error e => return .error e
  | .ok map =>
    let ([type], [key]) := finished sh (← get).env [((sh.put map t).run {}).1] | return stop "unknown" c
    if let some r := sh.byApply[applyKey key]? then
      let d := sh.names[r]!
      let some (.thmInfo w) := sh.ctx.env.find? d | return stop "unknown" d
      let here := levelOrder key
      let there := levelOrder (arranged sh sh.ctx.env [w.type]).head!
      let levels := w.levelParams.toArray.map fun p =>
        ((there.idxOf? p).bind (here[·]?)).bind (v.levelParams.idxOf? ·)
      return .ok { name := d, levels := some levels }
    if let some (d, proof) := reordered? sh key then return .ok { name := d, value := some (v.levelParams, proof) }
    fill c v type

/-- Translates a proof and gives it to the kernel. -/
unsafe def fill (c : Name) (v : TheoremVal) (type : Expr) : WM (Except String Image) := do
  let sh ← read
  let [value] := sh.source [v.value] | return stop "unknown" c
  match ← imagesOf [value] with
  | .error e => return .error e
  | .ok map =>
    let w ← get
    let [value] := arrangeTerms w.env sh.inverse [((sh.put map value).run {}).1] | return stop "unknown" c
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
  let plain := literals ci.type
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
      let [e] := arrangeTerms env sh.inverse ((es.mapM (sh.put map)).run {}).1 | return none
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

/-- Tries to prove every hole. -/
unsafe def decide_ (holes : Array Hole) : WM (Array Hole) := do
  let sh ← read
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
    let shown ← if sh.wanted.isNone && sh.key.isNone then shown? hole.source hole.type else pure none
    set before
    out := out.push { hole with verdict, shown }
  return out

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
  let out ← decide_ holes
  let w ← get
  return { theory, entries := words.size, attempts, holes := out, filled := w.order.map (w.filled[·]!) }

/-- Images of the constants of a statement, or the first that has none. Only an auxiliary
definition may be taken apart. -/
unsafe def statementImages (constants : Array Name) : WM (Except Name (Std.HashMap Name Image)) := do
  let sh ← read
  let mut map : Std.HashMap Name Image := {}
  for d in constants do
    match ← image d with
    | .error _ => return .error d
    | .ok i =>
      let auxiliary := (sh.row[d]?).any (sh.table.auxiliary.get! · == 1)
      if i.value.isSome && !auxiliary && !(sh.ctx.env.find? d matches some (.thmInfo _)) then return .error d
      map := map.insert d i
  return .ok map

/-- The same with a given dictionary, on some of the theorems. Those that it does not change are
not listed. A statement that cannot be translated as written gets a second try with its
instances unfolded. -/
unsafe def exploreKey (number : Nat) (theory : Theory) (sources : Array Nat) : WM Outcome := do
  let sh ← read
  let env := sh.ctx.env
  let mut attempts := #[]
  let mut holes : Array Hole := #[]
  let mut seen : Std.HashSet H := {}
  for r in sources do
    let c := sh.names[r]!
    let some (.thmInfo v) := env.find? c | continue
    let mut t := literals v.type
    let constants := turnedIn env sh.words [t]
    if !constants.any sh.words.moved.contains then continue
    let mut images ← statementImages constants
    if images matches .error _ then
      let plain := (settled sh.ctx [t]).head!
      if let .ok map ← statementImages (turnedIn env sh.words [plain]) then
        t := plain
        images := .ok map
    let map ← match images with
      | .ok map => pure map
      | .error d =>
        attempts := attempts.push (c, "no entry", d.toString)
        continue
    let ([type], [last]) := finished sh env [((sh.put map t).run {}).1] | continue
    let code := statementKey last
    if let some r := sh.byStatement[code]? then
      attempts := attempts.push (c, "known", sh.names[r]!.toString)
      continue
    if let some (d, _) := reordered? sh last then
      attempts := attempts.push (c, "known", d.toString)
      continue
    match ← ask env (.defnDecl (statementDecl (`Consilean.Hole ++ .num .anonymous number) v.levelParams type)) with
    | .error e => attempts := attempts.push (c, "not a statement", e)
    | .ok _ =>
      attempts := attempts.push (c, "hole", code.hex)
      if !seen.contains code then
        seen := seen.insert code
        holes := holes.push { key := code, source := c, type, levelParams := v.levelParams }
  let out ← decide_ holes
  let w ← get
  return { theory, entries := (sh.key.getD {}).size, attempts, holes := out, filled := w.order.map (w.filled[·]!) }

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
  /-- A dictionary to use instead of the learned ones. -/
  key : Option System.FilePath := none
  extras : Option System.FilePath := none

/-- Theorems that share one environment when a dictionary is given. Part of the definition: it
decides which proofs can be used again. -/
def portion : Nat := 2000

/-- For each position of the image, the old one, from disjoint cycles as in `3 4, 6 7 8`. -/
def readCycles (text : String) : Option (Array Nat) := do
  let cycles ← (text.splitOn ",").mapM fun c => ((c.splitOn " ").filter (!·.isEmpty)).mapM (·.toNat?)
  let size := cycles.foldl (fun m c => c.foldl max m) 0
  let mut order := Array.range size
  for cycle in cycles do
    let c := cycle.toArray
    for h : k in [0:c.size] do
      order := order.set! (c[(k + 1) % c.size]! - 1) (c[k] - 1)
  return order

/-- Reads an order such as `3 4, 6 (1 2)`, where the first two arguments of the sixth move too.
None when arguments move deeper than that. -/
def readOrder (text : String) : Option (Array Nat × Array (Nat × Array Nat)) := do
  let mut plain := #[]
  let mut inner := #[]
  let mut rest := text
  while rest.contains '(' do
    let before := (rest.splitOn "(").head!
    let after := "(".intercalate ((rest.splitOn "(").drop 1)
    let inside := (after.splitOn ")").head!
    if inside.contains '(' then none
    rest := ")".intercalate ((after.splitOn ")").drop 1)
    let parts := before.splitOn ","
    plain := plain ++ parts.dropLast.toArray
    let position ← (((parts.getLast!).splitOn " ").filter (!·.isEmpty)).head?.bind (·.toNat?)
    inner := inner.push (position - 1, ← readCycles inside)
  plain := plain ++ (rest.splitOn ",").toArray
  let cycles := plain.toList.filter fun c => (c.splitOn " ").any (!·.isEmpty)
  return (← if cycles.isEmpty then some #[] else readCycles (",".intercalate cycles), inner)

/-- Reads a key and what `lean/KeyExtras.lean` adds to it. Entries whose source is a theorem are the
answers, and are dropped here. -/
def readKey (env : Environment) (names : Array Name) (path : System.FilePath) (extras : Option System.FilePath) :
    IO (Std.HashMap Name (Option Image) × Words) := do
  let byText : Std.HashMap String Name := names.foldl (init := {}) fun m n => m.insert n.toString n
  let mut key : Std.HashMap Name (Option Image) := {}
  let mut words : Words := {}
  let mut moves : Std.HashMap Name (Array Nat) := {}
  if let some extras := extras then
    for line in (← IO.FS.lines extras).extract 1 do
      if line.isEmpty then continue
      let [kind, name, value] := line.splitOn "\t" | throw <| IO.userError s!"bad line {line}"
      let some c := byText[name]? | continue
      match kind, readCycles value, value.toNat? with
      | "fixed", _, _ => words := { words with fixed := words.fixed.insert c }
      | "free", _, _ => words := { words with free := words.free.insert c }
      | "levels", some order, _ => moves := moves.insert c order
      | "argument", _, some n => words := { words with argument := words.argument.insert c (if n == 0 then none else some (n - 1)) }
      | _, _, _ => throw <| IO.userError s!"bad line {line}"
  for line in (← IO.FS.lines path).extract 1 do
    if line.isEmpty then continue
    let [source, target, order, _] := line.splitOn "\t" | throw <| IO.userError s!"bad entry {line}"
    let (some c, some d) := (byText[source]?, byText[target]?) | continue
    let (some ci, some di) := (env.find? c, env.find? d) | continue
    if ci matches .thmInfo _ then continue
    if key.contains c then continue
    let i := (readOrder order).map fun (o, inner) =>
      ({ name := d, order := o, inner, levels := (moves[c]?).map fun m =>
        (Array.range di.levelParams.length).map fun k => some (m[k]?.getD k) } : Image)
    key := key.insert c i
    words := { words with has := words.has.insert c }
    if i.all (!·.isSame c) then
      words := { words with moved := words.moved.insert c }
  return (key, words)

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

/-- Learns dictionaries from pairs of theorems of one shape and uses them, one theory pair at a time. -/
unsafe def learned (opts : Options) (sh : Shared) (say : String → IO Unit) (visible : Array Fact) : IO (Array Outcome) := do
  let (env, names, row, table) := (sh.ctx.env, sh.names, sh.row, sh.table)
  let mut groups : Std.HashMap Nat (Array Fact) := {}
  for f in visible do groups := groups.alter table.shape[f.row]! fun a => some ((a.getD #[]).push f)
  let classes := ((groups.toArray.map (·.2)).filter (·.size ≥ 2)).qsort fun x y => x[0]!.row < y[0]!.row
  let readings := (← inParallel opts.threads classes.size fun i => do
    let some members := classes[i]? | return #[]
    let terms := members.map fun f => match env.find? names[f.row]! with
      | some ci => (arranged sh env [ci.type]).head!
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
  inParallel opts.threads kept.size fun i => do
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

/-- Uses the given dictionary, some theorems at a time. -/
unsafe def keyed (opts : Options) (sh : Shared) (say : String → IO Unit) (visible : Array Nat) : IO (Array Outcome) := do
  inParallel opts.threads ((visible.size + portion - 1) / portion) fun i => do
    let theory : Theory := { source := `key, target := `key, pairs := #[] }
    let work : Work := {
      env := sh.ctx.env, dictionary := {}, prefix_ := `Consilean.Hole ++ .num .anonymous i
      neutral := ByteArray.mk (Array.replicate sh.names.size 0) }
    let (outcome, _) ← (exploreKey i theory (visible.extract (i * portion) ((i + 1) * portion))).run sh |>.run work
    say s!"part {i}: {outcome.holes.size} holes, {outcome.filled.size} proofs"
    return outcome

unsafe def search (opts : Options) (out : String) (modules : List String) : IO Unit := do
  let begun ← IO.monoMsNow
  let say (s : String) : IO Unit := do IO.eprintln s!"{((← IO.monoMsNow) - begun) / 1000} s: {s}"
  let (env, names) ← load modules
  let ctx : Ctx := { env, recipe := opts.recipe }
  let table ← readTable opts.table names
  -- A given dictionary speaks of the library's own argument order.
  let orders ← if opts.key.isSome then pure {} else pure (← orderAll ctx names).orders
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

  let visible := facts.filter fun f => table.auxiliary.get! f.row == 0 && hidden.get! f.row == 0
  if let some path := opts.key then
    let (key, words) ← readKey env names path opts.extras
    sh := { sh with key := some key, words }
    let start := sh
    let signatures := (← inParallel opts.threads pieces fun i => do
      let mut found : Array (H × Nat) := #[]
      for r in rowsOf i do
        if hidden.get! r == 1 then continue
        let some (.thmInfo v) := env.find? names[r]! | continue
        let [t] := settled start.ctx [v.type] | continue
        found := found.push (signature t, r)
      return found).flatten
    sh := { sh with bySignature := signatures.foldl (init := {}) fun m (h, r) => m.alter h fun a => some ((a.getD #[]).push r) }
    say s!"{key.size} entries, {words.moved.size} of them change something"
  let outcomes ← if opts.key.isSome then keyed opts sh say (visible.map (·.row)) else learned opts sh say visible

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

/-! ## Links that a dictionary lacks

A definition without an entry is translated with the entries there are. If another constant of the
library equals the translation by definition, the two are linked. The kernel decides. Constants
are taken after everything they are built on, so a new link is there for the definitions above it.
The definitions are the H11 amendments in `docs/PREREGISTRATION.md`. -/

/-- Constants of types and definitions that a candidate may share with a translation. More are
not given to the kernel. -/
def candidateLimit : Nat := 50

/-- The kernel's limit for one question while links are learned, a tenth of Lean's default. -/
def patience : USize := heartbeats / 10

/-- A definition after translation, as the kernel accepted it. -/
structure Turned where
  levelParams : List Name
  type : Expr
  value : Expr
  deriving Inhabited

structure Link where
  target : Name
  order : Array Nat := #[]
  levels : Option (Array (Option Nat)) := none
  deriving Inhabited

/-- What is known of a constant without an entry. `turned` is for a definition whose type stays and
whose value does not: it stays in types, and its translation is used in values. `open_` is for one
whose type does not stay, with its translation if the kernel accepts it. -/
inductive Fate where
  | stays
  | turned (it : Turned)
  | open_ (it : Option Turned)
  deriving Inhabited

structure Learner where
  ctx : Ctx
  names : Array Name
  row : Std.HashMap Name Nat
  table : Table
  key : Std.HashMap Name (Option Image)
  words : Words
  fate : Std.HashMap Name Fate := {}
  /-- Definitions and inductive types without an entry, by the signature of their type. -/
  index : Std.HashMap H (Array Name) := {}

structure Job where
  env : Environment
  /-- Theorems whose statement changes. Only the statement of a proof matters in a definition, so
  each becomes an assumption with the translated statement. -/
  proofs : Std.HashMap Name (Except String Image) := {}

abbrev LM := ReaderT Learner (StateT Job IO)

/-- The result for one constant: what happened, a detail, and what is known from now on. -/
structure Answer where
  outcome : String
  detail : String := ""
  fate : Fate
  links : Array Link := #[]
  deriving Inhabited

def assumed : Name := `Consilean.Assumed
def translated : Name := `Consilean.Translated

/-- A type with every proof in it replaced by one constant. Which proof it is does not matter. -/
def proofless (env : Environment) (e : Expr) : Expr :=
  e.replace fun e => match e.getAppFn with
    | .const n _ => if assumed.isPrefixOf n || env.find? n matches some (.thmInfo _) then some (.const `Consilean.proof []) else none
    | _ => none

/-- A type in the form in which candidates are looked up. -/
def lookedUp (ctx : Ctx) (type : Expr) : Expr := proofless ctx.env (settled ctx [literals type]).head!

def inverseOrder (order : Array Nat) : Array Nat := (Array.range order.size).map fun k => (order.idxOf? k).getD k

/-- A part of a type that is linked. Arguments move only among the parameters, which a constructor,
field or recursor takes first. -/
def partOf (env : Environment) (c : Name) (type : Name) (i : Image) : Option Image := do
  let .inductInfo v ← env.find? type | none
  let .inductInfo w ← env.find? i.name | none
  if let some p := env.getProjectionFnInfo? c then
    let d ← (← getStructureInfo? env i.name).getProjFn? p.i
    return { i with name := d }
  match env.find? c with
  | some (.ctorInfo k) => return { i with name := ← w.ctors[k.cidx]? }
  | some (.recInfo r) =>
    if c != mkRecName type then none
    let d := mkRecName i.name
    let .recInfo s ← env.find? d | none
    -- A recursor has one more universe level in front, unless it only gives propositions.
    if r.levelParams.length != s.levelParams.length then none
    let more := r.levelParams.length - v.levelParams.length
    let levels := i.levels.map fun ls => (Array.range more).map some ++ ls.map (·.map (· + more))
    return { i with name := d, levels }
  | _ => none

mutual

/-- What a constant becomes while links are learned. In values, a definition without a
counterpart is taken apart. In types, only an auxiliary one is. -/
unsafe def learnedImage (inValue : Bool) (c : Name) : LM (Except String Image) := do
  let l ← read
  let env := l.ctx.env
  if let some entry := l.key[c]? then
    return match entry with
      | some i => .ok i
      | none => .error s!"moves arguments too deep\t{c}"
  match env.find? c with
  | some (.thmInfo v) => assumedImage c v
  | none => return .ok { name := c }
  | some _ =>
    if let some type := typeOf? env c then
      if type != c then
        match ← learnedImage inValue type with
        | .error e => return .error e
        | .ok i =>
          if i.isSame type then return .ok { name := c }
          match partOf env c type i with
          | some i => return .ok i
          | none => return .error s!"no counterpart\t{c}"
    match l.fate[c]? with
    | some .stays => return .ok { name := c }
    | some (.turned _) => return .ok { name := if inValue then translated ++ c else c }
    | some (.open_ (some it)) =>
      if inValue then return .ok { name := translated ++ c }
      -- An auxiliary definition in a type is taken apart, so that the type can be compared.
      if (l.row[c]?).any (l.table.auxiliary.get! · == 1) then return .ok { name := c, value := some (it.levelParams, it.value) }
      return .error s!"no counterpart\t{c}"
    | _ => return .error s!"no counterpart\t{c}"

unsafe def learnedImages (inValue : Bool) (es : List Expr) (preset : List (Name × Image) := []) : LM (Except String (Std.HashMap Name Image)) := do
  let l ← read
  let mut map : Std.HashMap Name Image := {}
  for c in turnedIn l.ctx.env l.words es do
    if let some (_, i) := preset.find? (·.1 == c) then
      map := map.insert c i
      continue
    match ← learnedImage inValue c with
    | .error e => return .error e
    | .ok i => map := map.insert c i
  return .ok map

unsafe def assumedImage (c : Name) (v : TheoremVal) : LM (Except String Image) := do
  if let some r := (← get).proofs[c]? then return r
  let l ← read
  let type := literals v.type
  let answer ← learnedImages false [type]
  let result : Except String Image ← match answer with
    | .error e => pure (.error e)
    | .ok map =>
      if map.fold (init := true) fun ok d i => ok && i.isSame d then pure (.ok { name := c })
      else
        let type := ((turn l.ctx.env l.words map type).run {}).1
        match ← assume_ (assumed ++ c) v.levelParams type with
        | .error e => pure (.error s!"{e}\t{c}")
        | .ok _ => pure (.ok { name := assumed ++ c })
  modify fun w => { w with proofs := w.proofs.insert c result }
  return result

/-- Adds an assumption, after those that its statement mentions. -/
unsafe def assume_ (name : Name) (levelParams : List Name) (type : Expr) : LM (Except String Unit) := do
  bring [type]
  if (← get).env.contains name then return .ok ()
  match ← ask (← get).env (.axiomDecl { name, levelParams, type, isUnsafe := false }) patience with
  | .error e => return .error e
  | .ok env =>
    modify fun w => { w with env }
    return .ok ()

/-- Adds the translated definitions and the assumptions that some terms mention. Those definitions
were accepted when they were made, so the kernel does not look at them again. -/
unsafe def bring (es : List Expr) : LM Unit := do
  for c in constantsIn es do
    if (← get).env.contains c then continue
    if assumed.isPrefixOf c then
      let own := c.replacePrefix assumed .anonymous
      if let some (.thmInfo v) := (← read).ctx.env.find? own then discard <| assumedImage own v
    else if translated.isPrefixOf c then
      let it ← match (← read).fate[c.replacePrefix translated .anonymous]? with
        | some (.turned it) | some (.open_ (some it)) => pure it
        | _ => continue
      bring [it.type, it.value]
      let decl := Declaration.defnDecl { name := c, levelParams := it.levelParams, type := it.type, value := it.value, hints := .abbrev, safety := .safe }
      if let .ok env := (← get).env.addDeclCore 0 0 decl none (doCheck := false) then modify fun w => { w with env }

end

/-- One hash for terms that differ in names of variables only. -/
unsafe def plainKey (levelParams : List Name) (es : List Expr) : H :=
  namedHash levelParams (es.map fun e => ((bare false e).run {}).1)

/-- A type with its first variables in another order. None when a type would come before a
variable it mentions. -/
def permuted (order : Array Nat) (type : Expr) : Option Expr := do
  let n := order.size
  let mut body := type
  let mut vars := #[]
  let mut types := #[]
  for k in [0:n] do
    let .forallE _ t b _ := body | none
    let x := Expr.fvar ⟨.num `arg k⟩
    types := types.push (t.instantiateRev vars)
    vars := vars.push x
    body := b
  let last := body.instantiateRev vars
  let moved := order.map (vars[·]!)
  let mut out := last.abstract moved
  for k in (List.range n).reverse do
    let t := types[order[k]!]!
    if (List.range (n - k)).any fun j => t.containsFVar moved[k + j]!.fvarId! then none
    out := .forallE `_ (t.abstract (moved.extract 0 k)) out .default
  return out

def piCount : Expr → Nat
  | .forallE _ _ b _ => piCount b + 1
  | .mdata _ b => piCount b
  | _ => 0

/-- `fun x₁ … xₙ => target` on the arguments in their new order, with variables from `type`. -/
def applied (type : Expr) (target : Expr) (order : Array Nat) : Expr :=
  let n := order.size
  let rec go (k : Nat) (e : Expr) : Expr :=
    match k, e with
    | k + 1, .forallE x t b i => .lam x t (go k b) i
    | _, _ => mkAppN target (order.map fun old => .bvar (n - 1 - old))
  go n type

/-- The level of a type that is known to be one. -/
def levelOf (env : Environment) (type : Expr) : Option Level :=
  match Kernel.check env {} type with
  | .ok s => match Kernel.whnf env {} s with
    | .ok (.sort l) => some l
    | _ => none
  | _ => none

/-- Whether the kernel finds two terms of one type equal by definition. -/
def askEqual (env : Environment) (levelParams : List Name) (type a b : Expr) : IO (Except String Unit) := do
  let some l := levelOf env type | return .error "not a type"
  let eq := mkApp3 (.const ``Eq [l]) type a b
  let proof := mkApp2 (.const ``Eq.refl [l]) type a
  return (← ask env (.thmDecl { name := `Consilean.equal, levelParams, type := eq, value := proof }) patience).map fun _ => ()

/-- The links to a candidate that its type allows: the orders of arguments, with the same order
first, and what becomes of the universe levels. -/
unsafe def fitting (l : Learner) (levelParams : List Name) (type : Expr) (di : ConstantInfo) : Array Link := Id.run do
  let there := lookedUp l.ctx di.type
  let wanted := applyKey there
  let thereLevels := levelOrder there
  let n := min (piCount type) 24
  let mut orders : Array (Array Nat) := #[#[]]
  for i in [0:n] do
    for j in [i + 1:n] do orders := orders.push (((Array.range (j + 1)).set! i j).set! j i)
  let here := lookedUp l.ctx type
  -- A dual can move more than two arguments, as in `f : X ⟶ Y` and `g : Y ⟶ Z`.
  if let some (places, _) := matched here there then
    let mut order := places
    while order.back? == some (order.size - 1) && !order.isEmpty do order := order.pop
    if !orders.contains order then orders := orders.push order
  let mut out := #[]
  for order in orders do
    let some moved := permuted order here | continue
    if applyKey moved != wanted then continue
    let mine := levelOrder moved
    let levels := (di.levelParams.toArray.mapIdx fun k p =>
      match (thereLevels.idxOf? p).bind (mine[·]?) with
      | some q => levelParams.idxOf? q
      | none => if k < levelParams.length then some k else none)
    let same := levels == (Array.range levelParams.length).map some
    out := out.push { target := di.name, order, levels := if same then none else some levels }
  return out

/-- Whether a definition is nothing but another definition of the same type under a new name. -/
def isAlias (env : Environment) (ci : ConstantInfo) : Bool :=
  match ci with
  | .defnInfo v => match v.value.consumeMData.eta with
    | .const d us => us == v.levelParams.map .param && (env.getProjectionFnInfo? d).isNone && match env.find? d with
      | some (.defnInfo w) => w.type.instantiateLevelParams w.levelParams us == v.type
      | _ => false
    | _ => false
  | _ => false

def Link.image (k : Link) : Image := { name := k.target, order := k.order, levels := k.levels }

def Link.constant (k : Link) (levelParams : List Name) (name : Name) : Expr :=
  .const name <| match k.levels with
    | none => levelParams.map .param
    | some ls => (ls.map fun p => ((p.bind (levelParams[·]?)).map Level.param).getD .zero).toList

/-- A proof of `target` from a proof `h` of `type`, when the two are one statement with its variables
in two orders. -/
def reorderedFrom (known : Array Expr) (target type h : Expr) : Option Expr := do
  if target == type then return h
  let (places, _) ← matched target type known
  let (xs, given, _) := telescope `x target
  let body := (mkAppN h (places.map (xs[·]!))).abstract xs
  return (List.range xs.size).foldr (init := body) fun i b => .lam `x ((given[i]!).abstractRange i xs) b .default

/-- The variables of a type and their types, up to `count` of them. -/
def openedArgs (count : Nat) (type : Expr) : Array Expr × Array Expr := Id.run do
  let mut body := type
  let mut vars := #[]
  let mut types := #[]
  for k in [0:count] do
    let .forallE _ t b _ := body.consumeMData | break
    types := types.push (t.instantiateRev vars)
    vars := vars.push (.fvar ⟨.num `arg k⟩)
    body := b
  return (vars, types)

def closedOver (lambda : Bool) (vars types : Array Expr) (count : Nat) (body : Expr) : Expr :=
  (List.range count).foldr (init := body.abstractRange count vars) fun i b =>
    let t := types[i]!.abstractRange i vars
    if lambda then .lam `x t b .default else .forallE `x t b .default

/-- A constructor of the target on the arguments of a translated one. Data fields go over as they
are. A proposition can have its variables in another order. -/
def rebuilt (env : Environment) (type ctor ctorType : Expr) (params : Nat) (order : Array Nat) : Option Expr := do
  let (vars, types) := openedArgs (piCount type) type
  let mut rest := ctorType
  let mut args := #[]
  for i in [0:vars.size] do
    let .forallE _ wanted b _ := rest.consumeMData | none
    let a ← if i < params then pure vars[(order[i]?).getD i]! else
      let own := types[i]!
      if own == wanted then pure vars[i]! else
        match levelOf env (closedOver false vars types i own) with
        | some l => if l.isEquiv .zero then pure ((reorderedFrom vars wanted own vars[i]!).getD vars[i]!) else pure vars[i]!
        | none => none
    args := args.push a
    rest := b.instantiate1 a
  return closedOver true vars types vars.size (mkAppN ctor args)

/-- Whether two families of propositions say the same up to the order of their variables. -/
def askSameStatement (env : Environment) (levelParams : List Name) (type a b aValue bValue : Expr) (order : Array Nat) : IO (Except String Unit) := do
  let (vars, types) := openedArgs (piCount type) type
  let moved := (Array.range vars.size).map fun i => vars[(order[i]?).getD i]!
  let (p, q) := (aValue.beta vars, bValue.beta moved)
  let h := Expr.fvar ⟨`given⟩
  let side (from_ to fromName : Expr) : Option Expr :=
    (reorderedFrom vars to from_ h).map fun e => .lam `h fromName (e.abstract #[h]) .default
  let (p', q') := (mkAppN a vars, mkAppN b moved)
  let (some go, some back) := (side p q p', side q p q') | return .error "another statement"
  let proof := closedOver true vars types vars.size (mkApp4 (.const ``Iff.intro []) p' q' go back)
  let type := closedOver false vars types vars.size (mkApp2 (.const ``Iff []) p' q')
  return (← ask env (.thmDecl { name := `Consilean.same, levelParams, type, value := proof }) patience).map fun _ => ()

/-- Whether the translated constructors of a type are those of the target, one by one. -/
unsafe def sameConstructors (c : Name) (v : InductiveVal) (k : Link) : LM (Except String Unit) := do
  let l ← read
  let env := l.ctx.env
  let some (.inductInfo w) := env.find? k.target | return .error "not a type"
  if v.ctors.length != w.ctors.length || v.numParams != w.numParams || v.numIndices != w.numIndices || k.order.size > v.numParams then
    return .error "another shape"
  for (a, b) in v.ctors.zip w.ctors do
    let some ci := env.find? a | return .error "another shape"
    let type := literals ci.type
    match ← learnedImages false [type] [(c, k.image)] with
    | .error e => return .error e
    | .ok map =>
      let type := ((turn env (if map.contains c then { l.words with has := l.words.has.insert c } else l.words) map type).run {}).1
      bring [type]
      let value := applied type (k.constant v.levelParams b) k.order
      let here := (← get).env
      let try_ (value : Expr) := ask here (.defnDecl { name := translated ++ a, levelParams := v.levelParams, type, value, hints := .opaque, safety := .safe }) patience
      match ← try_ value with
      | .ok _ => continue
      | .error e =>
        let ctor := k.constant v.levelParams b
        let some di := env.find? b | return .error e
        let some value := rebuilt here type ctor (di.type.instantiateLevelParams di.levelParams ctor.constLevels!) v.numParams k.order | return .error e
        if (← try_ value) matches .error _ then return .error e
  return .ok ()

/-- Looks for the constants that a definition or type is linked to. -/
unsafe def learnOne (c : Name) : LM Answer := do
  let l ← read
  let env := l.ctx.env
  let some ci := env.find? c | return { outcome := "unknown", fate := .open_ none }
  let auxiliary := (l.row[c]?).any (l.table.auxiliary.get! · == 1)
  let type := literals ci.type
  let blocked (e : String) : Answer := { outcome := "blocked", detail := e.replace "\t" " ", fate := .open_ none }
  let map ← match ← learnedImages false [type] with
    | .error e => return blocked e
    | .ok map => pure map
  let same (map : Std.HashMap Name Image) (but : Name := .anonymous) : Bool := map.fold (init := true) fun ok d i => ok && (d == but || i.isSame d)
  let here := ((turn env l.words map type).run {}).1
  let code := plainKey ci.levelParams
  let keeps := same map || code [type] == code [here] || code (settled l.ctx [type]) == code (settled l.ctx [here])
  let candidates (kind : ConstantInfo → Bool) : Array ConstantInfo :=
    let all := ((l.index[signature (lookedUp l.ctx here)]?).getD #[]).filterMap fun d =>
      if l.key.contains d then none else (env.find? d).bind fun di =>
        if kind di && di.levelParams.length == ci.levelParams.length then some di else none
    all
  -- With many candidates, those built on the same constants come first.
  let parts (es : List Expr) : Std.HashSet Name :=
    Std.HashSet.ofArray ((constantsIn es).filter fun d => !(env.find? d matches some (.thmInfo _)) && !assumed.isPrefixOf d && !translated.isPrefixOf d)
  let nearest (found : Array ConstantInfo) (own : List Expr) (terms : ConstantInfo → List Expr) : Array ConstantInfo := Id.run do
    if found.size ≤ candidateLimit then return found
    let mine := parts own
    let near := found.map fun di =>
      let theirs := parts (terms di)
      (theirs.fold (init := mine.fold (init := 0) fun n d => if theirs.contains d then n else n + 1) fun n d => if mine.contains d then n else n + 1, di)
    return ((near.qsort fun x y => x.1 < y.1 || (x.1 == y.1 && x.2.name.toString < y.2.name.toString)).map (·.2)).extract 0 candidateLimit
  match ci with
  | .defnInfo v =>
    if v.safety != .safe then return { outcome := "unsafe", fate := if keeps then .stays else .open_ none }
    let value := literals v.value
    let map' ← match ← learnedImages true [value] with
      | .error e => return { blocked e with fate := if keeps then .stays else .open_ none }
      | .ok map => pure map
    if keeps && same map' then return { outcome := "stays", fate := .stays }
    let there := ((turn env l.words map' value).run {}).1
    if keeps && code [value] == code [there] then return { outcome := "stays", fate := .stays }
    -- What has a type such as `LT (Fin n)` is used where nothing is translated, so it stays.
    if keeps && fixedResult l type then return { outcome := "fixed", fate := .stays }
    let it : Turned := { levelParams := v.levelParams, type := here, value := there }
    bring [here, there]
    -- An auxiliary definition is never linked. It can be taken apart.
    let name := translated ++ c
    let made ← ask (← get).env (.defnDecl { v with name, type := here, value := there, all := [name] }) patience
    let .ok made := made | return { outcome := "not a definition", detail := match made with | .error e => e | _ => "", fate := if keeps then .stays else .open_ none }
    let fate := if keeps then Fate.turned it else .open_ (some it)
    let image := Expr.const name (v.levelParams.map .param)
    let says := (piResult here).isProp
    let plain (e : Expr) : H := code [proofless env (settled l.ctx [e]).head!]
    if keeps then
      let own := Expr.const c (v.levelParams.map .param)
      if (← askEqual made v.levelParams here image own) matches .ok _ then return { outcome := "stays", fate := .stays }
      if says && (← askSameStatement made v.levelParams here image own there value #[]).toBool then return { outcome := "stays", fate := .stays }
    if auxiliary then return { outcome := "auxiliary", fate }
    -- Another name for a definition, as a deprecated one, would compete with the definition.
    if isAlias env ci then return { outcome := "alias", fate }
    let found := nearest (candidates (· matches .defnInfo _)) [there] fun di => [literals (di.value?.getD (.sort .zero))]
    let mut links : Array Link := #[]
    let mut why := "another type"
    for di in found do
      for k in fitting l v.levelParams here di do
        if di.name == c && k.order.isEmpty then continue
        let target := k.constant v.levelParams k.target
        let mut answer ← askEqual made v.levelParams here image (applied here target k.order)
        if says && !answer.toBool then
          if let some value := di.value? then
            answer ← askSameStatement made v.levelParams here image target there (value.instantiateLevelParams di.levelParams target.constLevels!) k.order
        match answer with
        | .error e => why := s!"{di.name}: {e}"
        | .ok _ =>
          links := links.push k
          break
    -- Of several equal ones, the one that is written like the translation, if it is the only one.
    if links.size > 1 then
      let written := plain there
      let close := links.filter fun k => match (env.find? k.target).bind (·.value?) with
        | some value =>
          let target := k.constant v.levelParams k.target
          let args := openedArgs k.order.size here
          let value := literals (value.instantiateLevelParams ((env.find? k.target).map (·.levelParams)).get! target.constLevels!)
          plain (closedOver true args.1 args.2 args.1.size (value.beta (k.order.map (args.1[·]!)))) == written
        | none => false
      if close.size == 1 then links := close
    return settle links found.size why here fate
  | .inductInfo v =>
    if v.all.length != 1 then
      return { outcome := "mutual", fate := if keeps then .stays else .open_ none }
    if keeps then
      if (← sameConstructors c v { target := c }) matches .ok _ then return { outcome := "stays", fate := .stays }
    let shape (di : ConstantInfo) : Bool := match di with
      | .inductInfo w => w.ctors.length == v.ctors.length && w.numParams == v.numParams && w.numIndices == v.numIndices &&
          (v.ctors.zip w.ctors).all fun (a, b) => match env.find? a, env.find? b with
            | some (.ctorInfo x), some (.ctorInfo y) => x.numFields == y.numFields
            | _, _ => false
      | _ => false
    let types (v : InductiveVal) : List Expr := v.ctors.filterMap fun a => (env.find? a).map fun ci => literals ci.type
    let own := types v
    let own := match ← learnedImages false own [(c, { name := c })] with
      | .ok map => ((own.mapM (turn env l.words map)).run {}).1
      | .error _ => own
    let found := nearest (candidates shape) own fun di => match di with
      | .inductInfo w => (types w).map (·.replace fun e => if e.isConstOf w.name then some (.const c []) else none)
      | _ => []
    let mut links : Array Link := #[]
    let mut why := "another type"
    for di in found do
      for k in fitting l v.levelParams here di do
        if di.name == c && k.order.isEmpty then continue
        match ← sameConstructors c v k with
        | .error e => why := s!"{di.name}: {e}"
        | .ok _ =>
          links := links.push k
          break
    return settle links found.size why here (if keeps then .stays else .open_ none)
  | _ => return if keeps then { outcome := "stays", fate := .stays } else { outcome := "no value", fate := .open_ none }
where
  fixedResult (l : Learner) (type : Expr) : Bool := match type with
    | .forallE _ _ b _ | .mdata _ b => fixedResult l b
    | e => match e.getAppFn with
      | .const n _ => isFixed l.ctx.env l.words n e.getAppArgs
      | _ => false
  piResult : Expr → Expr
    | .forallE _ _ b _ | .mdata _ b => piResult b
    | e => e
  settle (links : Array Link) (tried : Nat) (why : String) (type : Expr) (fate : Fate) : Answer :=
    if tried == 0 then { outcome := "no candidate", detail := (toString type).take 600 |>.toString, fate }
    else if links.isEmpty then { outcome := "no equal", detail := s!"{tried}, {why}", fate }
    else if links.size == 1 then { outcome := "linked", detail := (links.map (·.target.toString)).toList.head!, fate, links }
    else { outcome := "ambiguous", detail := " ".intercalate (links.map (·.target.toString)).toList, fate }

/-- For every constant that is neither a theorem nor part of a type, how many layers of such
constants are below it. What a theorem states counts, and its proof does not. -/
unsafe def layers (threads : Nat) (env : Environment) (names : Array Name) (row : Std.HashMap Name Nat) : IO (Array (Array Nat)) := do
  let whole (c : Name) : Name := (typeOf? env c).getD c
  let terms (ci : ConstantInfo) : List Expr := match ci with
    | .thmInfo v => [v.type]
    | .defnInfo v => [v.type, v.value]
    | .opaqueInfo v => [v.type]
    | .inductInfo v => v.type :: v.ctors.filterMap fun c => (env.find? c).map (·.type)
    | _ => [ci.type]
  let direct := (← inParallel threads ((names.size + chunk - 1) / chunk) fun i => do
    let mut found : Array (Array Nat) := #[]
    for r in [i * chunk : min ((i + 1) * chunk) names.size] do
      let some ci := env.find? names[r]! | throw <| IO.userError s!"{names[r]!} is missing"
      let block := match ci with
        | .inductInfo v => v.all
        | _ => []
      let uses := (constantsIn (terms ci)).filterMap fun c => let c := whole c; if block.contains c then none else row[c]?
      found := found.push (uses.filter (· != r))
    return found).flatten
  -- The depth of a constant, by a walk that does not recurse. A cycle is cut where it closes.
  let theorem_ := names.foldl (init := ByteArray.empty) fun b n => b.push (if env.find? n matches some (.thmInfo _) then 1 else 0)
  let mut depth : Array Nat := Array.replicate names.size 0
  let mut state := ByteArray.mk (Array.replicate names.size 0)
  for root in [0:names.size] do
    let mut stack := #[root]
    while !stack.isEmpty do
      let r := stack.back!
      if state.get! r == 2 then stack := stack.pop
      else if state.get! r == 1 then
        stack := stack.pop
        state := state.set! r 2
        -- A theorem adds no layer of its own.
        let mut most := 0
        for d in direct[r]! do most := max most (depth[d]! + if theorem_.get! d == 1 then 0 else 1)
        depth := depth.set! r most
      else
        state := state.set! r 1
        for d in direct[r]! do if state.get! d == 0 then stack := stack.push d
  let mut out : Array (Array Nat) := #[]
  for h : r in [0:names.size] do
    if theorem_.get! r == 1 || whole names[r] != names[r] then continue
    while out.size ≤ depth[r]! do out := out.push #[]
    out := out.modify depth[r]! (·.push r)
  return out

def cyclesOf (order : Array Nat) : String := Id.run do
  let mut seen : Array Nat := #[]
  let mut out : Array String := #[]
  for k in [0:order.size] do
    if seen.contains k || order[k]! == k then continue
    -- `readCycles` sends the first of a cycle to the place before it.
    let mut cycle := #[k]
    let mut next := (order.idxOf? k).getD k
    while next != k && !cycle.contains next do
      cycle := cycle.push next
      next := (order.idxOf? next).getD next
    seen := seen ++ cycle
    out := out.push (" ".intercalate (cycle.map fun i => toString (i + 1)).toList)
  return ", ".intercalate out.toList

/-- Writes `<out>.links`, a key with the learned entries only, `<out>.levels`, what belongs to them
in the file of extras, and `<out>.fates`, what happened to every constant that does not stay. -/
unsafe def learn (opts : Options) (out : String) (modules : List String) : IO Unit := do
  let begun ← IO.monoMsNow
  let say (s : String) : IO Unit := do IO.eprintln s!"{((← IO.monoMsNow) - begun) / 1000} s: {s}"
  let (env, names) ← load modules
  let ctx : Ctx := { env, recipe := opts.recipe }
  let table ← readTable opts.table names
  let row : Std.HashMap Name Nat := Id.run do
    let mut m := Std.HashMap.emptyWithCapacity names.size
    for h : i in [0:names.size] do m := m.insert names[i] i
    return m
  let some path := opts.key | throw <| IO.userError "no key to start from"
  let (key, words) ← readKey env names path opts.extras
  say s!"{names.size} constants, {key.size} entries"
  let layers ← layers opts.threads env names row
  say s!"{layers.size} layers, {layers.foldl (· + ·.size) 0} constants in them"
  let pieces := (names.size + chunk - 1) / chunk
  let signatures := (← inParallel opts.threads pieces fun i => do
    let mut found : Array (H × Name) := #[]
    for r in [i * chunk : min ((i + 1) * chunk) names.size] do
      let c := names[r]!
      if table.auxiliary.get! r == 1 || (env.getProjectionFnInfo? c).isSome || key.contains c then continue
      match env.find? c with
      | some ci@(.defnInfo _) | some ci@(.inductInfo _) =>
        if isAlias env ci then continue
        found := found.push (signature (lookedUp ctx ci.type), c)
      | _ => pure ()
    return found).flatten
  let index := signatures.foldl (init := {}) fun m (h, c) => m.alter h fun a => some ((a.getD #[]).push c)
  let mut l : Learner := { ctx, names, row, table, key, words, index }
  say s!"{signatures.size} candidates"
  let mut lines := #[]
  let mut more := #[]
  let mut fates := #[]
  let mut done : Array String := #[]
  let mut round := 0
  let mut again := true
  while again && round < 10 do
    round := round + 1
    again := false
    fates := #[]
    let mut count := 0
    l := { l with fate := {} }
    for h : depth in [0:layers.size] do
      let todo := layers[depth].filter fun r => !l.key.contains names[r]!
      let start := l
      let since ← IO.monoMsNow
      let answers ← inParallel opts.threads todo.size fun i => do
        let c := names[todo[i]!]!
        let since ← IO.monoMsNow
        let (a, _) ← (learnOne c).run start |>.run { env }
        let spent := (← IO.monoMsNow) - since
        if spent > 20000 then say s!"{c}: {spent / 1000} s, {a.outcome} {a.detail}"
        return (c, a)
      let spent := (← IO.monoMsNow) - since
      if spent > 5000 then say s!"layer {depth}: {todo.size} constants in {spent / 1000} s"
      -- Two constants of one layer can ask for one target. Then neither gets it.
      let mut asked : Std.HashMap Name (Array Name) := {}
      for (c, a) in answers do
        for k in a.links do asked := asked.alter k.target fun x => some ((x.getD #[]).push c)
      let chosen : Std.HashMap Name Name := answers.foldl (init := {}) fun m (c, a) => match a.links[0]? with
        | some k => m.insert c k.target
        | none => m
      for (c, a) in answers do
        let mut a := a
        if let some k := a.links[0]? then
          let rivals := ((asked[k.target]?).getD #[]).filter (· != c)
          let back := (chosen[k.target]?).getD c
          let byOther := ((asked[c]?).getD #[]).filter (· != k.target)
          if rivals.isEmpty && back == c && byOther.isEmpty then
            if !l.key.contains c then
              count := count + 1
              let back : Link := { target := c, order := inverseOrder k.order, levels := k.levels.map fun ls =>
                (Array.range ls.size).map fun p => ls.findIdx? (· == some p) }
              for (x, k) in if k.target == c then [(c, k)] else [(c, k), (k.target, back)] do
                let type := env.find? x matches some (.inductInfo _)
                let parts := if !type then [] else partsOf env x |>.filterMap fun p => (partOf env p x k.image).map (p, ·)
                for (p, i) in (x, k.image) :: parts do
                  if l.key.contains p then continue
                  l := { l with key := l.key.insert p (some i), words := { l.words with has := l.words.has.insert p, moved := l.words.moved.insert p } }
                  lines := lines.push s!"{p}\t{i.name}\t{cyclesOf i.order}\t{if i.levels.isSome then 1 else 0}"
                  if let some ls := i.levels then
                    more := more.push s!"levels\t{p}\t{cyclesOf ((ls.mapIdx fun k q => q.getD k))}"
          else a := { a with outcome := "ambiguous", detail := " ".intercalate ((rivals ++ byOther ++ #[k.target]).map (·.toString)).toList }
        if !l.key.contains c then l := { l with fate := l.fate.insert c a.fate }
        if a.outcome != "stays" then fates := fates.push s!"{c}\t{a.outcome}\t{a.detail.map fun x => if x == '\n' || x == '\t' then ' ' else x}\t{round}\t{depth}"
    say s!"round {round}: {count} links"
    again := count > 0
    -- The outcome of a linked constant is kept from the round that linked it.
    done := done ++ fates.filter fun s => (s.splitOn "\t")[1]? == some "linked"
  let write (end_ head : String) (rows : Array String) : IO Unit := IO.FS.writeFile (out ++ end_) ("\n".intercalate (head :: rows.toList) ++ "\n")
  write ".links" "source\ttarget\treorder\tuniverse_reorder" lines
  write ".levels" "kind\tname\tvalue" more
  write ".fates" "name\toutcome\tdetail\tround\tlayer" (done ++ fates.filter fun s => (s.splitOn "\t")[1]? != some "linked")
where
  /-- Constructors, recursor and fields of a type. -/
  partsOf (env : Environment) (t : Name) : List Name := match env.find? t with
    | some (.inductInfo v) => v.ctors ++ [mkRecName t] ++ ((getStructureInfo? env t).map fun info =>
        (List.range info.fieldNames.size).filterMap fun i => info.getProjFn? i).getD []
    | _ => []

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
    | "--key" :: file :: rest => go { opts with key := some file } rest
    | "--extras" :: file :: rest => go { opts with extras := some file } rest
    | "--hide" :: file :: rest => go { opts with hide := some file } rest
    | "--threads" :: n :: rest => go { opts with threads := n.toNat! } rest
    | "--learn" :: out :: m :: ms => do
      learn opts out (m :: ms)
      return 0
    | out :: m :: ms => do
      search opts out (m :: ms)
      return 0
    | _ => do
      IO.eprintln "usage: holes --recipe <file> --table <hashes.tsv> [--hide <names.txt>] [--key <key.tsv> [--extras <extras.tsv>]] [--threads <n>] <out> <module> [<module> ...]"
      return 2

end Consilean.Holes

unsafe def main (args : List String) : IO UInt32 := Consilean.Holes.cli args
