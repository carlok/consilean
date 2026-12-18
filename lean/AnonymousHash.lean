import Lean

/-!
# Anonymous content hash

    anonymous-hash [--recipe <file>] [--statements] <out.tsv> <module> [<module> ...]
    anonymous-hash [--recipe <file>] --check <names.txt> <out.tsv> <module> [<module> ...]

Imports the modules, hashes every constant of the environment over its elaborated
terms, and writes one TSV row per constant. The definition is the H5 amendment in
`docs/PREREGISTRATION.md`. No constant, namespace, field, or binder name enters a
hash. Lean core only, so it compiles without Mathlib.

With a recipe, terms are rewritten by the rules of the H6 and H7 amendments before they are
hashed. Without one, the hash is that of H5. Constants over the step limit are listed in
`<out.tsv>.over`. With a rule that reorders, `<out.tsv>.orders` lists the operation classes
with their order, and `<out.tsv>.recursors` the constants that use a recursor of a
reordered class. `--statements` writes `<out.tsv>.statements`: for every theorem, a hash
of its rewritten statement in which constants count by name.

`--check` writes no hash. It asks the kernel whether the rewritten terms of the listed
constants are definitionally equal to the originals, and whether undoing the reordering
gives the rewritten terms back.

Columns: name, module, kind, projection (0/1), auxiliary (0/1), size, hash, deps.
`deps` are 0-based row numbers of the constants in the hashed terms.
-/

open Lean

namespace Consilean.AnonymousHash

/-! ## A 128-bit hash of a tagged node. Two lanes, not cryptographic. -/

structure H where
  a : UInt64
  b : UInt64
  deriving Inhabited, BEq

@[inline] def rotl (x r : UInt64) : UInt64 := (x <<< r) ||| (x >>> (64 - r))

@[inline] def fmix (k : UInt64) : UInt64 :=
  let k := (k ^^^ (k >>> 33)) * 0xff51afd7ed558ccd
  let k := (k ^^^ (k >>> 33)) * 0xc4ceb9fe1a85ec53
  k ^^^ (k >>> 33)

@[inline] def absorbA (h k : UInt64) : UInt64 :=
  let h := h ^^^ (rotl (k * 0x87c37b91114253d5) 31 * 0x4cf5ad432745937f)
  rotl h 27 * 5 + 0x52dce729

@[inline] def absorbB (h k : UInt64) : UInt64 :=
  let h := h ^^^ (rotl (k * 0x9e3779b97f4a7c15) 33 * 0xbf58476d1ce4e5b9)
  rotl h 31 * 5 + 0x38495ab5

@[inline] def H.word (h : H) (k : UInt64) : H := ⟨absorbA h.a k, absorbB h.b k⟩

@[inline] def H.add (h k : H) : H :=
  ⟨absorbA (absorbA h.a k.a) k.b, absorbB (absorbB h.b k.b) k.a⟩

@[inline] def start (tag : UInt64) : H := ⟨absorbA 0x243f6a8885a308d3 tag, absorbB 0x13198a2e03707344 tag⟩

@[inline] def H.done (h : H) : H :=
  let a := h.a + h.b
  let b := h.b + a
  let a := fmix a
  let b := fmix b
  let a := a + b
  ⟨a, b + a⟩

partial def H.nat (h : H) (n : Nat) : H :=
  if n < 18446744073709551616 then (h.word 0).word n.toUInt64
  else ((h.word 1).word (n % 18446744073709551616).toUInt64).nat (n / 18446744073709551616)

def H.string (h : H) (s : String) : H := Id.run do
  let bytes := s.toUTF8
  let mut h := h.word bytes.size.toUInt64
  let mut w : UInt64 := 0
  let mut k : UInt64 := 0
  for byte in bytes do
    w := (w <<< 8) ||| byte.toUInt64
    k := k + 1
    if k == 8 then
      h := h.word w
      w := 0
      k := 0
  return h.word w

def hexWord (x : UInt64) : String :=
  let s := String.ofList (Nat.toDigits 16 x.toNat)
  "".pushn '0' (16 - s.length) ++ s

def H.hex (h : H) : String := hexWord h.a ++ hexWord h.b

/-! ## Tags. One per kind of node, so inputs of different shape never coincide. -/

namespace Tag
def bvar : UInt64 := 1
def sort : UInt64 := 2
def const : UInt64 := 3
def app : UInt64 := 4
def lam : UInt64 := 5
def pi : UInt64 := 6
def letE : UInt64 := 7
def natLit : UInt64 := 8
def strLit : UInt64 := 9
def proj : UInt64 := 10
def inBlock : UInt64 := 11
def lzero : UInt64 := 20
def lsucc : UInt64 := 21
def lmax : UInt64 := 22
def limax : UInt64 := 23
def lparam : UInt64 := 24
def thm : UInt64 := 40
def defn : UInt64 := 41
def ax : UInt64 := 42
def opq : UInt64 := 43
def quot : UInt64 := 44
def block : UInt64 := 45
def unsafeBlock : UInt64 := 46
def roleType : UInt64 := 50
def roleCtor : UInt64 := 51
def roleRec : UInt64 := 52
def roleProj : UInt64 := 53
def roleUnsafe : UInt64 := 54
end Tag

/-! ## Terms -/

/-- A hash and the number of nodes of the term, counted as a tree. -/
structure R where
  h : H
  size : Nat
  deriving Inhabited

/-- How references resolve while one constant, or one block, is hashed. -/
structure Scope where
  levelParams : List Name
  /-- Position in the block being hashed. Empty outside a block. -/
  inBlock : List Name
  known : Std.HashMap Name R
  /-- Constants count by name. Used to compare terms, never for the hash of a constant. -/
  byName : Bool := false

def H.lt (x y : H) : Bool := x.a < y.a || (x.a == y.a && x.b < y.b)

/-- The arguments of a `max`, with nested `max` flattened. -/
def maxArgs : Level → Array Level → Array Level
  | .max l r, acc => maxArgs r (maxArgs l acc)
  | l, acc => acc.push l

/-- Lean orders the arguments of `max` by parameter name. They are hashed in the
order of their own hashes instead, so no name decides the order. -/
partial def hashLevel (ps : List Name) : Level → H
  | .zero => (start Tag.lzero).done
  | .succ l => ((start Tag.lsucc).add (hashLevel ps l)).done
  | l@(.max ..) =>
    let args := ((maxArgs l #[]).map (hashLevel ps)).qsort H.lt
    (args.foldl H.add ((start Tag.lmax).word args.size.toUInt64)).done
  | .imax l r => (((start Tag.limax).add (hashLevel ps l)).add (hashLevel ps r)).done
  | .param n => match ps.idxOf? n with
    | some i => ((start Tag.lparam).word i.toUInt64).done
    | none => panic! s!"universe parameter {n} is not declared"
  | .mvar _ => panic! "universe metavariable in a compiled term"

def hashConst (s : Scope) (n : Name) : H :=
  if s.byName then ((start Tag.const).word n.hash).done else
  match s.inBlock.idxOf? n with
  | some i => ((start Tag.inBlock).word i.toUInt64).done
  | none => match s.known[n]? with
    | some r => r.h
    | none => panic! s!"{n} is referenced before it is hashed"

def binderTag : BinderInfo → UInt64
  | .default => 0
  | .implicit => 1
  | .strictImplicit => 2
  | .instImplicit => 3

/-- Keyed by pointer. `Expr`'s own equality ignores binder kinds, which are hashed. -/
structure Ptr where
  e : Expr

unsafe instance : BEq Ptr := ⟨fun x y => ptrAddrUnsafe x.e == ptrAddrUnsafe y.e⟩
unsafe instance : Hashable Ptr := ⟨fun x => fmix (ptrAddrUnsafe x.e).toUInt64⟩

unsafe abbrev M := StateM (Std.HashMap Ptr R)

mutual

unsafe def hashExpr (s : Scope) (e : Expr) : M R := do
  match e with
  | .bvar i => return ⟨((start Tag.bvar).word i.toUInt64).done, 1⟩
  | .sort l => return ⟨((start Tag.sort).add (hashLevel s.levelParams l)).done, 1⟩
  | .const n us =>
    let h := (start Tag.const).add (hashConst s n)
    return ⟨(us.foldl (fun h u => h.add (hashLevel s.levelParams u)) h).done, 1⟩
  | .lit (.natVal n) => return ⟨((start Tag.natLit).nat n).done, 1⟩
  | .lit (.strVal v) => return ⟨((start Tag.strLit).string v).done, 1⟩
  | .mdata _ e => hashExpr s e
  | .fvar _ | .mvar _ => panic! "free variable in a compiled term"
  | _ =>
    if let some r := (← get)[Ptr.mk e]? then return r
    let r ← hashNode s e
    modify (·.insert ⟨e⟩ r)
    return r

unsafe def hashNode (s : Scope) (e : Expr) : M R := do
  match e with
  | .app f x =>
    let f ← hashExpr s f
    let x ← hashExpr s x
    return ⟨(((start Tag.app).add f.h).add x.h).done, f.size + x.size + 1⟩
  | .lam _ t b i => binder Tag.lam t b i
  | .forallE _ t b i => binder Tag.pi t b i
  | .letE _ t v b nondep =>
    let t ← hashExpr s t
    let v ← hashExpr s v
    let b ← hashExpr s b
    let h := (start Tag.letE).word (if nondep then 1 else 0)
    return ⟨(((h.add t.h).add v.h).add b.h).done, t.size + v.size + b.size + 1⟩
  | .proj n i x =>
    let x ← hashExpr s x
    return ⟨((((start Tag.proj).add (hashConst s n)).word i.toUInt64).add x.h).done, x.size + 1⟩
  | _ => unreachable!
where
  binder (tag : UInt64) (t b : Expr) (i : BinderInfo) : M R := do
    let t ← hashExpr s t
    let b ← hashExpr s b
    return ⟨((((start tag).word (binderTag i)).add t.h).add b.h).done, t.size + b.size + 1⟩

end

unsafe def hashTerms (s : Scope) (tag : UInt64) (terms : List Expr) : R := Id.run do
  let mut cache : Std.HashMap Ptr R := {}
  let mut h := start tag
  let mut size := 0
  for e in terms do
    let (r, c) := (hashExpr s e).run cache
    cache := c
    h := h.add r.h
    size := size + r.size
  return ⟨h.done, size⟩

/-! ## The rewrite rules of H6

A recipe is a list of rules, applied to every term before it is hashed. The rules are
in the H6 amendments. None of them names a declaration, except `optParam` and
`autoParam`. Names are used to look things up, never to compare or to order. -/

/-- `order NAME params … args …`: for each new position, the old one, from 1. -/
structure Hint where
  cls : Name
  params : List Nat
  args : List Nat
  deriving BEq

structure Recipe where
  /-- `U`: a class projection of an instance that unfolds to a constructor becomes the field. -/
  unfold : Bool := false
  /-- `P`: a chain of parent projections becomes the preferred chain with the same ends. -/
  path : Bool := false
  /-- `E`: `optParam α v` and `autoParam α t` become `α`. -/
  erase : Bool := false
  /-- Definitions that the recipe unfolds by name. -/
  named : List Name := []
  /-- `O`: every operation class gets the order with the smallest hash. -/
  order : Bool := false
  hints : List Hint := []

def Recipe.isEmpty (r : Recipe) : Bool :=
  !(r.unfold || r.path || r.erase || r.order) && r.named.isEmpty && r.hints.isEmpty

def Recipe.reorders (r : Recipe) : Bool := r.order || !r.hints.isEmpty

def Recipe.line (r : Recipe) (words : List String) : Except String Recipe := do
  match words with
  | [] => return r
  | ["unfold", "instances"] => return { r with unfold := true }
  | ["prefer", "parent", "paths"] => return { r with path := true }
  | ["erase", "hints"] => return { r with erase := true }
  | ["order", "operations"] => return { r with order := true }
  | ["unfold", name] => return { r with named := if r.named.contains name.toName then r.named else r.named ++ [name.toName] }
  | "order" :: name :: "params" :: rest =>
    let some split := rest.idxOf? "args" | throw "`order` needs `params` and `args`"
    let numbers (words : List String) : Except String (List Nat) := words.mapM fun w =>
      match w.toNat? with
      | some n => pure n
      | none => throw s!"{w} is not a position"
    let hint : Hint := ⟨name.toName, ← numbers (rest.take split), ← numbers (rest.drop (split + 1))⟩
    if r.hints.contains hint then return r
    if r.hints.any (·.cls == hint.cls) then throw s!"two orders for {name}"
    return { r with hints := r.hints ++ [hint] }
  | _ => throw s!"unknown rule: {" ".intercalate words}"

/-- One rule per line. `#` starts a comment. -/
def Recipe.parse (text : String) : Except String Recipe := do
  let mut r : Recipe := {}
  for line in text.splitOn "\n" do
    let code := (line.splitOn "#").headD ""
    r ← r.line ((code.split Char.isWhitespace).toList.map (·.toString) |>.filter (· != ""))
  return r

/-- Unfolding steps one constant may take. -/
def stepLimit : Nat := 100000

structure Ctx where
  env : Environment
  recipe : Recipe
  /-- Also hash the statement of every theorem with constants by name. -/
  statements : Bool := false

/-- A position in the class hierarchy: a class, its universes and arguments, and the instance. -/
structure Node where
  cls : Name
  us : List Level
  args : Array Expr
  inst : Expr

/-- A way up the hierarchy from a fixed class. -/
structure Route where
  node : Node
  links : Array Name := #[]
  positions : Array Nat := #[]
  aux : Nat := 0

structure RState where
  /-- Rewritten terms, and weak head normal forms, of the constant at hand. -/
  done : Std.HashMap ExprStructEq Expr := {}
  /-- Applications with their parts rewritten, so that a shared prefix stays shared. -/
  spines : Std.HashMap ExprStructEq Expr := {}
  heads : Std.HashMap ExprStructEq Expr := {}
  steps : Nat := 0
  /-- For a class and a chain of links, the preferred chain. Kept between constants. -/
  chains : Std.HashMap (Name × List Name) (Array Name) := {}
  routes : Std.HashMap Name (Array Route) := {}

abbrev RM := ReaderT Ctx (StateM RState)

def over : RM Bool := return (← get).steps > stepLimit
def tick : RM Unit := modify fun s => { s with steps := s.steps + 1 }

/-- Field `i` of a constructor application. -/
def field? (env : Environment) (e : Expr) (i : Nat) : Option Expr := do
  let .const n _ := e.getAppFn | none
  let .ctorInfo c ← env.find? n | none
  e.getAppArgs[c.numParams + i]?

def unfolds (env : Environment) (n : Name) : Bool :=
  match getReducibilityStatusCore env n with
  | .reducible | .instanceReducible => true
  | _ => false

def natCtor (e : Expr) : Expr :=
  match e with
  | .lit (.natVal 0) => .const ``Nat.zero []
  | .lit (.natVal (n + 1)) => .app (.const ``Nat.succ []) (.lit (.natVal n))
  | _ => e

/-- Weak head normal form, unfolding `reducible` and `instance_reducible` definitions.
A recursor reduces when its major premise reduces to a constructor. -/
partial def whnf (e : Expr) : RM Expr := do
  match e with
  | .mdata _ b => whnf b
  | .letE _ _ v b _ => whnf (b.instantiate1 v)
  | .app .. | .const .. | .proj .. =>
    if ← over then return e
    if let some r := (← get).heads[ExprStructEq.mk e]? then return r
    let r ← go e
    modify fun s => { s with heads := s.heads.insert ⟨e⟩ r }
    return r
  | _ => return e
where
  go (e : Expr) : RM Expr := do
    let env := (← read).env
    let args := e.getAppArgs
    match e.getAppFn with
    | .mdata _ f => whnf (mkAppN f args)
    | .letE _ _ v b _ => whnf (mkAppN (b.instantiate1 v) args)
    | f@(.lam ..) => whnf (f.beta args)
    | .proj _ i s =>
      let some x := field? env (← whnf s) i | return e
      tick
      whnf (x.beta args)
    | .const n us =>
      if let some p := env.getProjectionFnInfo? n then
        let some s := args[p.numParams]? | return e
        let some x := field? env (← whnf s) p.i | return e
        tick
        return ← whnf (x.beta (args.extract (p.numParams + 1) args.size))
      match env.find? n with
      | some (.defnInfo v) =>
        if !unfolds env n then return e
        tick
        whnf ((v.value.instantiateLevelParams v.levelParams us).beta args)
      | some (.recInfo v) =>
        let some major := args[v.getMajorIdx]? | return e
        let major := natCtor (← whnf major)
        let .const c _ := major.getAppFn | return e
        let some rule := v.rules.find? (·.ctor == c) | return e
        tick
        let given := args.extract 0 (v.numParams + v.numMotives + v.numMinors)
        let fields := major.getAppArgs
        let fields := fields.extract (fields.size - rule.nfields) fields.size
        let rest := args.extract (v.getMajorIdx + 1) args.size
        whnf ((rule.rhs.instantiateLevelParams v.levelParams us).beta (given ++ fields ++ rest))
      | _ => return e
    | _ => return e

/-- Whether a structure is a class, read off its projections. -/
def isClassStructure (env : Environment) (s : Name) : Bool :=
  match getStructureInfo? env s with
  | some info => info.fieldInfo.any fun f => (env.getProjectionFnInfo? f.projFn).any (·.fromClass)
  | none => false

/-- For a parent projection of a class: its number of parameters, and whether it is
auxiliary, which means it builds the parent from fields instead of reading it. -/
def parentLink? (env : Environment) (n : Name) : Option (Nat × Bool) :=
  if let some p := env.getAuxParentProjectionInfo? n then
    if p.fromClass then some (p.numParams, true) else none
  else if let some p := env.getProjectionFnInfo? n then
    if !p.fromClass then none
    else match env.find? p.ctorName with
      | some (.ctorInfo c) =>
        match getStructureInfo? env c.induct with
        | some info => if info.parentInfo.any (·.projFn == n) then some (p.numParams, false) else none
        | none => none
      | _ => none
  else none

/-- The class a parent projection starts from: the type of its last named argument. -/
def linkSource? (env : Environment) (link : Name) : Option Name := do
  let (params, _) ← parentLink? env link
  let mut type := (← env.find? link).type
  for _ in [0:params] do
    let .forallE _ _ b _ := type.consumeMData | none
    type := b
  let .forallE _ self _ _ := type.consumeMData | none
  let .const cls _ := self.consumeMData.getAppFn | none
  return cls

/-- One step up. The class of the result is read off the type of the projection. -/
def Node.up (env : Environment) (x : Node) (link : Name) : Option Node := do
  let ci ← env.find? link
  let given := x.args.push x.inst
  let mut type := ci.type.instantiateLevelParams ci.levelParams x.us
  for _ in given do
    type := type.consumeMData
    let .forallE _ _ b _ := type | none
    type := b
  let parent := (type.instantiateRev given).consumeMData
  let .const cls us := parent.getAppFn | none
  return ⟨cls, us, parent.getAppArgs, mkAppN (.const link x.us) given⟩

def sameClass (x y : Node) : RM Bool := do
  if x.cls != y.cls || x.us != y.us || x.args.size != y.args.size then return false
  return x.args == y.args

/-- A class with variables for its universes, its parameters, and the instance. -/
def generic (env : Environment) (cls : Name) : Option Node := do
  let .inductInfo v ← env.find? cls | none
  let args := (Array.range v.numParams).map fun i => Expr.bvar (v.numParams - i)
  return ⟨cls, v.levelParams.map .param, args, .bvar 0⟩

def Route.better (x y : Route) : Bool :=
  if x.links.size != y.links.size then x.links.size < y.links.size
  else (x.positions.zip y.positions).findSome? (fun (i, j) => if i == j then none else some (i < j)) |>.getD false

/-- The value of a definition that the recipe unfolds by name. -/
def named? (ctx : Ctx) (n : Name) (us : List Level) : Option Expr :=
  if !ctx.recipe.named.contains n then none
  else match ctx.env.find? n with
    | some (.defnInfo v) => some (v.value.instantiateLevelParams v.levelParams us)
    | _ => none

mutual

/-- Rewrites every subterm until no rule applies. -/
partial def rewrite (e : Expr) : RM Expr := do
  match e with
  | .mdata _ b => rewrite b
  | .bvar _ | .sort _ | .lit _ | .fvar _ | .mvar _ => return e
  | .const n us =>
    let some value := named? (← read) n us | return e
    if ← over then return e
    tick
    rewrite value
  | _ =>
    if ← over then return e
    if let some r := (← get).done[ExprStructEq.mk e]? then return r
    let r ← match ← atRoot e with
      | some e => rewrite e
      | none =>
        let e ← inside e
        match ← preferred e with
        | some e => rewrite e
        | none => return e
    modify fun s => { s with done := s.done.insert ⟨e⟩ r }
    return r

/-- Rules `U` and `E` at the root. -/
partial def atRoot (e : Expr) : RM (Option Expr) := do
  let { env, recipe, .. } ← read
  let args := e.getAppArgs
  match e.getAppFn with
  | .const n us =>
    if let some value := named? (← read) n us then
      tick
      return some (value.beta args)
    if recipe.erase && (n == ``optParam || n == ``autoParam) && args.size ≥ 2 then
      return some (mkAppN args[0]! (args.extract 2 args.size))
    if !recipe.unfold then return none
    let some p := env.getProjectionFnInfo? n | return none
    if !p.fromClass then return none
    let some s := args[p.numParams]? | return none
    let some x := field? env (← whnf s) p.i | return none
    tick
    return some (x.beta (args.extract (p.numParams + 1) args.size))
  | .proj c i s =>
    if !recipe.unfold || !isClassStructure env c then return none
    let some x := field? env (← whnf s) i | return none
    tick
    return some (x.beta args)
  | _ => return none

partial def inside (e : Expr) : RM Expr := do
  match e with
  | .app f x =>
    -- No rule applies to a prefix that does not apply to the whole application.
    if let some r := (← get).spines[ExprStructEq.mk e]? then return r
    let f ← if f.isApp then inside f else rewrite f
    let r := e.updateApp! f (← rewrite x)
    modify fun s => { s with spines := s.spines.insert ⟨e⟩ r }
    return r
  | .lam _ t b _ => return e.updateLambdaE! (← rewrite t) (← rewrite b)
  | .forallE _ t b _ => return e.updateForallE! (← rewrite t) (← rewrite b)
  | .letE _ t v b _ => return e.updateLetE! (← rewrite t) (← rewrite v) (← rewrite b)
  | .proj _ _ s => return e.updateProj! (← rewrite s)
  | _ => return e

/-- Rule `P`. The chain with the same ends that is preferred, if it is another one. -/
partial def preferred (e : Expr) : RM (Option Expr) := do
  let { env, recipe, .. } ← read
  if !recipe.path then return none
  let mut links : List Name := []
  let mut x := e
  let mut start : Option Node := none
  repeat
    let .const n us := x.getAppFn | break
    let some (params, _) := parentLink? env n | break
    let args := x.getAppArgs
    if args.size != params + 1 then break
    let some cls := linkSource? env n | break
    links := n :: links
    x := args[params]!.consumeMData
    start := some ⟨cls, us, args.extract 0 params, x⟩
  let some from_ := start | return none
  let best ← bestChain from_.cls links
  if best.toList == links then return none
  let mut node := from_
  for link in best do
    let some next := node.up env link | return none
    node := next
  return some node.inst

/-- The preferred chain for a chain, worked out on variables. -/
partial def bestChain (cls : Name) (links : List Name) : RM (Array Name) := do
  if let some r := (← get).chains[(cls, links)]? then return r
  let env := (← read).env
  let mut best := links.toArray
  if let some start := generic env cls then
    let mut node := some start
    for link in links do node := node.bind (·.up env link)
    if let some goal := node then
      let goal ← settled goal
      for route in ← routesOf cls do
        if ← sameClass route.node goal then
          best := route.links
          break
  modify fun s => { s with chains := s.chains.insert (cls, links) best }
  return best

/-- Arguments after rule `U`, so that one class reached twice is recognised. -/
partial def settled (x : Node) : RM Node := do
  let before ← get
  let args ← withReader (fun c => { c with recipe := { unfold := c.recipe.unfold } }) do
    set { before with done := {}, heads := {}, spines := {}, steps := 0 }
    x.args.mapM rewrite
  modify fun s => { s with done := before.done, heads := before.heads, spines := before.spines, steps := before.steps }
  return { x with args }

/-- Every class above `cls` with its preferred chain. Chains that read the parent come
first, then those with one auxiliary link, and so on. Auxiliary links come last in a
chain, since rule `U` unfolds one that sits under a projection. Within a number of
auxiliary links, shorter chains first, then earlier parents first. -/
partial def routesOf (cls : Name) : RM (Array Route) := do
  if let some r := (← get).routes[cls]? then return r
  let env := (← read).env
  let mut found : Array Route := #[]
  let mut frontier : Array Route := #[]
  if let some start := generic env cls then
    found := #[{ node := start }]
    frontier := found
  let mut aux := 0
  while !frontier.isEmpty do
    -- `frontier` holds the routes with the current number of auxiliary links.
    if aux == 0 then
      let mut layer := frontier
      while !layer.isEmpty do
        let next ← extend layer false
        let mut fresh : Array Route := #[]
        for r in next do
          if !(← found.anyM fun s => sameClass s.node r.node) then
            found := found.push r
            fresh := fresh.push r
        frontier := frontier ++ fresh
        layer := fresh
    aux := aux + 1
    let next := (← extend frontier true).insertionSort Route.better
    frontier := #[]
    for r in next do
      if !(← found.anyM fun s => sameClass s.node r.node) then
        found := found.push r
        frontier := frontier.push r
  modify fun s => { s with routes := s.routes.insert cls found }
  return found

/-- Routes one link longer, in order. -/
partial def extend (routes : Array Route) (aux : Bool) : RM (Array Route) := do
  let env := (← read).env
  let mut out := #[]
  for r in routes do
    let some info := getStructureInfo? env r.node.cls | continue
    for h : i in [0:info.parentInfo.size] do
      let link := info.parentInfo[i].projFn
      let some (_, isAux) := parentLink? env link | continue
      if isAux != aux then continue
      let some node := r.node.up env link | continue
      let node ← settled node
      out := out.push { node, links := r.links.push link, positions := r.positions.push i, aux := r.aux + (if aux then 1 else 0) }
  return out

end

/-- The terms of one constant after the recipe, or none when it is over budget. -/
def rewriteTerms (ctx : Ctx) (keep : RState) (es : List Expr) : Option (List Expr) × RState :=
  let (out, s) := (es.mapM rewrite).run ctx |>.run { chains := keep.chains, routes := keep.routes }
  (if s.steps > stepLimit then none else some out, { chains := s.chains, routes := s.routes })

/-! ## Rule O of H7: one order for the parameters and arguments of an operation class

It runs after the rules above. The order of a class is chosen by the hashes of its
reorderings, or given by a hint. No name is read. -/

/-- A class with no parent and one field, which is not a proof. The terms are those
after the definitional rules. -/
structure Operation where
  cls : Name
  ctor : Name
  field : Name
  levelParams : List Name
  numParams : Nat
  /-- Leading binders of the type of the field, and which of them are explicit. -/
  numArgs : Nat
  explicit : Array Nat
  clsType : Expr
  ctorType : Expr
  fieldType : Expr
  deriving Inhabited

/-- For each new position, the old one, from 0. -/
structure Order where
  op : Operation
  params : Array Nat
  args : Array Nat
  levels : Array Nat
  deriving Inhabited

inductive Part where
  | cls | ctor | field
  deriving BEq

abbrev Orders := Std.HashMap Name (Part × Order)

def move {α : Type} [Inhabited α] (p : Array Nat) (xs : Array α) : Array α := p.map (xs[·]!)

def isIdentity (p : Array Nat) : Bool := p == Array.range p.size

def Order.moves (o : Order) : Bool := !(isIdentity o.params && isIdentity o.args && isIdentity o.levels)

def inversePermutation (p : Array Nat) : Array Nat := (Array.range p.size).map fun i => (p.idxOf? i).getD 0

def Order.inverse (o : Order) : Order :=
  { o with params := inversePermutation o.params, args := inversePermutation o.args, levels := inversePermutation o.levels }

structure Binder where
  name : Name
  type : Expr
  info : BinderInfo
  var : Expr
  deriving Inhabited

/-- Opens `n` leading binders of a `∀` or a `fun`. Variables are numbered from `first`. -/
def openBinders (n first : Nat) (e : Expr) : Option (Array Binder × Expr) := do
  let mut e := e
  let mut out : Array Binder := #[]
  for i in [0:n] do
    let var := Expr.fvar ⟨.num .anonymous (first + i)⟩
    match e with
    | .forallE name type body info | .lam name type body info =>
      out := out.push ⟨name, type, info, var⟩
      e := body.instantiate1 var
    | _ => none
  return (out, e)

/-- Closes binders again. None when the type of one mentions a later one. -/
def closeBinders (isPi : Bool) (xs : Array Binder) (body : Expr) : Option Expr :=
  let closed := xs.foldr (init := body) fun x body =>
    let body := body.abstract #[x.var]
    if isPi then .forallE x.name x.type body x.info else .lam x.name x.type body x.info
  -- A variable left over was used before it was bound.
  if xs.any fun x => (closed.find? (· == x.var)).isSome then none else some closed

/-- `e` applied to `k` new variables, under binders taken from its type. -/
def etaExpand (k : Nat) (type e : Expr) : Expr :=
  go k type
where
  go : Nat → Expr → Expr
    | 0, _ => mkAppN (e.liftLooseBVars 0 k) ((Array.range k).map fun i => .bvar (k - 1 - i))
    | j + 1, .forallE n t b i => .lam n t (go j b) i
    | _, _ => panic! "an operation has fewer arguments than its type says"

/-- A function with at least `k` leading `fun`s. Those it has are kept. -/
def saturate : Nat → Expr → Expr → Expr
  | 0, _, f => f
  | k + 1, .forallE _ _ type _, .lam n t b i => .lam n t (saturate k type b) i
  | k + 1, type, f => etaExpand (k + 1) type f

/-- Puts the leading `fun`s of `f` in another order. `f` may mention variables bound
outside it, so this works on indices. -/
def reorderFun (p : Array Nat) (f : Expr) : Expr := Id.run do
  if isIdentity p then return f
  let mut old : Array (Name × Expr × BinderInfo) := #[]
  let mut body := f
  for _ in p do
    let .lam n t b i := body | return panic! "an argument of a constructor is not a function"
    old := old.push (n, t, i)
    body := b
  let place := inversePermutation p
  let mut out := moved place p.size p.size body
  for k in (List.range p.size).reverse do
    let (n, t, i) := old[p[k]!]!
    out := .lam n (moved place p[k]! k t) out i
  return out
where
  /-- A term under the first `j` old binders, moved under the first `k` new ones. -/
  moved (place : Array Nat) (j k : Nat) (e : Expr) : Expr :=
    let vars := (Array.range j).map fun q =>
      let at_ := place[j - 1 - q]!
      if at_ < k then .bvar (k - 1 - at_)
      else if e.hasLooseBVar q then panic! "a type mentions a later argument"
      else .bvar 0
    (e.liftLooseBVars j k).instantiate vars

unsafe abbrev OM := ReaderT Orders (StateM (Std.HashMap Ptr Expr))

mutual

/-- Every application of an operation class, its constructor, or its field, in the new order. -/
unsafe def arrange (e : Expr) : OM Expr := do
  match e with
  | .bvar _ | .sort _ | .lit _ | .fvar _ | .mvar _ => return e
  | .mdata _ b => arrange b
  | _ =>
    if let some r := (← get)[Ptr.mk e]? then return r
    let r ← arrangeNode e
    modify (·.insert ⟨e⟩ r)
    return r

unsafe def arrangeNode (e : Expr) : OM Expr := do
  match e.getAppFn with
  | .const n us =>
    if let some (part, o) := (← read)[n]? then return ← arrangeHead part o n us e
  | .proj c _ s =>
    if let some (_, o) := (← read)[c]? then
      let args := e.getAppArgs
      if args.size < o.op.numArgs then panic! s!"a primitive projection of {c} has too few arguments"
      let args ← args.mapM arrange
      return mkAppN (e.getAppFn.updateProj! (← arrange s)) (move o.args (args.extract 0 o.op.numArgs) ++ args.extract o.op.numArgs args.size)
  | _ => pure ()
  match e with
  | .app f x => return e.updateApp! (← arrange f) (← arrange x)
  | .lam _ t b _ => return e.updateLambdaE! (← arrange t) (← arrange b)
  | .forallE _ t b _ => return e.updateForallE! (← arrange t) (← arrange b)
  | .letE _ t v b _ => return e.updateLetE! (← arrange t) (← arrange v) (← arrange b)
  | .proj _ _ s => return e.updateProj! (← arrange s)
  | _ => return e

unsafe def arrangeHead (part : Part) (o : Order) (n : Name) (us : List Level) (e : Expr) : OM Expr := do
  let args := e.getAppArgs
  let params := o.op.numParams
  let (type, full) := match part with
    | .cls => (o.op.clsType, params)
    | .ctor => (o.op.ctorType, params + 1)
    | .field => (o.op.fieldType, params + 1 + o.op.numArgs)
  if args.size < full then
    let mut type := type.instantiateLevelParams o.op.levelParams us
    for _ in args do type := type.bindingBody!
    return ← arrange (etaExpand (full - args.size) (type.instantiateRev args) e)
  let head := Expr.const n (move o.levels us.toArray).toList
  let rest ← (args.extract full args.size).mapM arrange
  -- The parameters move the same way in all three.
  let firsts := move o.params (← (args.extract 0 params).mapM arrange)
  match part with
  | .cls => return mkAppN head (firsts ++ rest)
  | .ctor =>
    let fieldType := (bodyAfter params (o.op.ctorType.instantiateLevelParams o.op.levelParams us)).bindingDomain!
    let f := saturate o.op.numArgs (fieldType.instantiateRev (args.extract 0 params)) args[params]!
    return mkAppN head (firsts.push (reorderFun o.args (← arrange f)) ++ rest)
  | .field =>
    let given ← (args.extract (params + 1) full).mapM arrange
    return mkAppN head (firsts.push (← arrange args[params]!) ++ move o.args given ++ rest)
where
  bodyAfter : Nat → Expr → Expr
    | 0, e => e
    | k + 1, e => bodyAfter k e.bindingBody!

end

/-- Whether a primitive projection of an operation class has fewer arguments than its field. -/
unsafe def hasShort (orders : Orders) (e : Expr) : StateM (Std.HashMap Ptr Bool) Bool := do
  match e with
  | .bvar _ | .sort _ | .lit _ | .fvar _ | .mvar _ | .const .. => return false
  | _ =>
    if let some r := (← get)[Ptr.mk e]? then return r
    let r ← match e with
      | .app .. =>
        let args := e.getAppArgs
        let f := e.getAppFn
        let head ← match f with
          | .proj c _ s => if args.size < needs c then pure true else hasShort orders s
          | _ => hasShort orders f
        pure head <||> args.anyM (hasShort orders)
      | .proj c _ s => if needs c > 0 then pure true else hasShort orders s
      | .lam _ t b _ | .forallE _ t b _ => hasShort orders t <||> hasShort orders b
      | .letE _ t v b _ => hasShort orders t <||> hasShort orders v <||> hasShort orders b
      | .mdata _ b => hasShort orders b
      | _ => pure false
    modify (·.insert ⟨e⟩ r)
    return r
where
  needs (c : Name) : Nat := ((orders[c]?).map (·.2.op.numArgs)).getD 0

/-- Eta-expands those projections. The kernel gives the class of the instance, in the
context `outer` of binders, innermost first. -/
unsafe def expandShort (env : Environment) (orders : Orders) (outer : List (Name × Expr × BinderInfo)) (e : Expr) :
    StateM (Std.HashMap Ptr Bool) Expr := do
  if !(← hasShort orders e) then return e
  match e with
  | .app .. | .proj .. =>
    let args ← e.getAppArgs.mapM (expandShort env orders outer)
    match e.getAppFn with
    | .proj c i s =>
      let s' ← expandShort env orders outer s
      let some (_, o) := orders[c]? | return mkAppN (.proj c i s') args
      let e' := mkAppN (.proj c i s') args
      if args.size ≥ o.op.numArgs then return e'
      let .const _ us := (classOf s).getAppFn | return panic! s!"no class for a projection of {c}"
      let mut type := o.op.ctorType.instantiateLevelParams o.op.levelParams us
      for _ in [0:o.op.numParams] do type := type.bindingBody!
      type := type.bindingDomain!.instantiateRev (classOf s).getAppArgs
      for _ in args do type := type.bindingBody!
      return etaExpand (o.op.numArgs - args.size) (type.instantiateRev args) e'
    | f => return mkAppN (← expandShort env orders outer f) args
  | .lam n t b i => return .lam n (← expandShort env orders outer t) (← expandShort env orders ((n, t, i) :: outer) b) i
  | .forallE n t b i => return .forallE n (← expandShort env orders outer t) (← expandShort env orders ((n, t, i) :: outer) b) i
  | .letE _ _ v b _ => expandShort env orders outer (b.instantiate1 v)
  | .mdata _ b => expandShort env orders outer b
  | _ => return e
where
  classOf (s : Expr) : Expr := Id.run do
    let closed := outer.foldl (fun b (n, t, i) => .lam n t b i) s
    match Kernel.check env {} closed with
    | .ok type =>
      let mut type := type
      for _ in outer do
        let .forallE _ _ b _ := type | return panic! "the type of an instance is not under its binders"
        type := b
      return type
    | .error _ => return panic! "the kernel gives no type for an instance"

unsafe def arrangeTerms (env : Environment) (orders : Orders) (es : List Expr) : List Expr :=
  let es := es.map fun e =>
    if (e.find? fun | .proj c _ _ => orders.contains c | _ => false).isNone then e
    else ((expandShort env orders [] e).run {}).1
  ((es.mapM arrange).run orders |>.run {}).1

/-- The universe parameters of an expression in the order of their first use. Those that
first appear in one level keep the order of the declaration, since Lean sorts `max` by name. -/
partial def levelsIn (all : List Name) (e : Expr) (seen : Array Nat) : Array Nat :=
  match e with
  | .sort l => level l seen
  | .const _ us => us.foldl (fun seen l => level l seen) seen
  | .app f x => levelsIn all x (levelsIn all f seen)
  | .lam _ t b _ | .forallE _ t b _ => levelsIn all b (levelsIn all t seen)
  | .letE _ t v b _ => levelsIn all b (levelsIn all v (levelsIn all t seen))
  | .proj _ _ b | .mdata _ b => levelsIn all b seen
  | _ => seen
where
  level (l : Level) (seen : Array Nat) : Array Nat :=
    (List.range all.length).foldl (init := seen) fun seen i =>
      if !seen.contains i && (Level.param all[i]!).occurs l then seen.push i else seen

/-- The type of a class and of its constructor in another order, with the order of its
universe parameters. None when the result is not well-formed. -/
def arrangeClass (op : Operation) (clsType ctorType : Expr) (params args : Array Nat) : Option (Expr × Expr × Array Nat) := do
  let (ps, result) ← openBinders op.numParams 0 clsType
  let (qs, rest) ← openBinders op.numParams 0 ctorType
  let .forallE fieldName fieldType _ fieldInfo := rest | none
  let (xs, value) ← openBinders op.numArgs op.numParams fieldType
  let ps := move params ps
  let xs := move args xs
  let levels := (ps.map (·.type) ++ xs.map (·.type) ++ #[value]).foldl (fun seen e => levelsIn op.levelParams e seen) #[]
  let levels := levels ++ (Array.range op.levelParams.length).filter (!levels.contains ·)
  let names := op.levelParams.toArray
  let target := mkAppN (.const op.cls (levels.map fun i => .param names[i]!).toList) (ps.map (·.var))
  let field ← closeBinders true xs value
  return (← closeBinders true ps result, ← closeBinders true (move params qs) (.forallE fieldName field target fieldInfo), levels)

/-- Permutations of `0 … n-1` in lexicographic order. -/
def permutations (n : Nat) : List (List Nat) :=
  go n (List.range n)
where
  go : Nat → List Nat → List (List Nat)
    | 0, _ => [[]]
    | k + 1, xs => xs.flatMap fun x => (go k (xs.erase x)).map (x :: ·)

/-- Moves only the explicit arguments of the field. -/
def Operation.fullArgs (op : Operation) (order : List Nat) : Array Nat :=
  (Array.range op.numArgs).map fun i => match op.explicit.idxOf? i with
    | some k => op.explicit[order[k]!]!
    | none => i

/-- Orders of the explicit arguments that keep arguments of one type in place relative to each other. -/
def Operation.argOrders (op : Operation) : List (List Nat) :=
  let types : Array Expr := Id.run do
    let some (_, rest) := openBinders op.numParams 0 op.ctorType | return #[]
    let some (xs, _) := openBinders op.numArgs op.numParams rest.bindingDomain! | return #[]
    return op.explicit.map (xs[·]!.type)
  (permutations op.explicit.size).filter fun order =>
    (List.range order.length).all fun j => (List.range j).all fun i =>
      order[i]! < order[j]! || types[order[i]!]! != types[order[j]!]!

def readPermutation (n : Nat) (p : List Nat) : Option (List Nat) :=
  if p.length == n && (List.range n).all (fun i => p.contains (i + 1)) then some (p.map (· - 1)) else none

/-! ## Comparing terms by name -/

/-- Eta-reduces every `fun`. Only used to compare. -/
unsafe def etaReduce (e : Expr) : StateM (Std.HashMap Ptr Expr) Expr := do
  match e with
  | .bvar _ | .sort _ | .lit _ | .fvar _ | .mvar _ | .const .. => return e
  | .mdata _ b => etaReduce b
  | _ =>
    if let some r := (← get)[Ptr.mk e]? then return r
    let r ← match e with
      | .app f x => return e.updateApp! (← etaReduce f) (← etaReduce x)
      | .lam _ t b _ =>
        let t ← etaReduce t
        match ← etaReduce b with
        | b@(.app f (.bvar 0)) => pure (if f.hasLooseBVar 0 then e.updateLambdaE! t b else f.lowerLooseBVars 1 1)
        | b => pure (e.updateLambdaE! t b)
      | .forallE _ t b _ => pure (e.updateForallE! (← etaReduce t) (← etaReduce b))
      | .letE _ t v b _ => pure (e.updateLetE! (← etaReduce t) (← etaReduce v) (← etaReduce b))
      | .proj _ _ s => pure (e.updateProj! (← etaReduce s))
      | _ => pure e
    modify (·.insert ⟨e⟩ r)
    return r

/-- A hash of terms in which constants count by name. Binder kinds count, binder names do not. -/
unsafe def namedHash (levelParams : List Name) (es : List Expr) : H :=
  (hashTerms ⟨levelParams, [], {}, true⟩ Tag.thm es).h

/-- Whether the reordered terms give the terms back, up to eta, when the order is undone. -/
unsafe def undoes (env : Environment) (orders : Orders) (levelParams : List Name) (before after : List Expr) : String :=
  let reduced (es : List Expr) := namedHash levelParams ((es.mapM etaReduce).run {}).1
  if namedHash levelParams before == namedHash levelParams after then "unchanged"
  else if reduced before == reduced (arrangeTerms env (orders.map fun _ (part, o) => (part, o.inverse)) after) then "restored"
  else "different"

/-! ## Constants -/

/-- What a constant is hashed as. -/
inductive Role where
  /-- On its own terms. -/
  | single
  /-- A type of an inductive block. -/
  | indType (block : List Name) (i : Nat)
  /-- A constructor, recursor, or projection of a block: role tag, type position, index. -/
  | part (block : List Name) (tag : UInt64) (i j : Nat)
  /-- A member of a recursive unsafe group. -/
  | unsafeGroup (group : List Name) (i : Nat)

def blockOf (env : Environment) (n : Name) : IO (List Name) := do
  match env.find? n with
  | some (.inductInfo v) => return v.all
  | _ => throw <| IO.userError s!"{n} is not an inductive type"

def position (block : List Name) (n : Name) : IO Nat :=
  match block.idxOf? n with
  | some i => return i
  | none => throw <| IO.userError s!"{n} is not in its own block"

/-- The terms the definition hashes: the type, and the value of a definition. -/
def terms : ConstantInfo → List Expr
  | .defnInfo v => [v.type, v.value]
  | ci => [ci.type]

def usesAny (group : List Name) (e : Expr) : Bool :=
  (e.find? fun | .const n _ => group.contains n | _ => false).isSome

def roleOf (env : Environment) (n : Name) (ci : ConstantInfo) : IO Role := do
  if let some p := env.getProjectionFnInfo? n then
    if let some (.ctorInfo c) := env.find? p.ctorName then
      let block ← blockOf env c.induct
      return .part block Tag.roleProj (← position block c.induct) p.i
  match ci with
  | .inductInfo v => return .indType v.all (← position v.all n)
  | .ctorInfo v =>
    let block ← blockOf env v.induct
    return .part block Tag.roleCtor (← position block v.induct) v.cidx
  | .recInfo v =>
    -- `T.rec` is the recursor of `T`. `T.rec_k` is the k-th one for a nested occurrence.
    let .str p s := n | throw <| IO.userError s!"unexpected recursor name {n}"
    if s == "rec" then return .part v.all Tag.roleRec (← position v.all p) 0
    let some k := (s.dropPrefix? "rec_").bind (·.toNat?)
      | throw <| IO.userError s!"unexpected recursor name {n}"
    return .part v.all Tag.roleRec (v.all.length + k - 1) 0
  | .defnInfo v =>
    if v.safety != .safe then
      let group := if v.all.contains n then v.all else [n]
      let mut recursive := false
      for m in group do
        if let some c := env.find? m then
          recursive := recursive || (terms c).any (usesAny group)
      if recursive then return .unsafeGroup group (← position group n)
    return .single
  | _ => return .single

/-- The terms of a constant. For a type, its own type and those of its constructors, in order. -/
def originalTerms (env : Environment) (ci : ConstantInfo) : IO (List Expr) := do
  match ci with
  | .inductInfo v =>
    let ctors ← v.ctors.mapM fun c => do
      let some ci := env.find? c | throw <| IO.userError s!"constructor {c} is missing"
      return ci.type
    return v.type :: ctors
  | _ => return terms ci

structure State where
  known : Std.HashMap Name R := {}
  /-- The hash of a block, keyed by its first member. -/
  blocks : Std.HashMap Name H := {}
  /-- Hashed terms of constants that are waiting for their references. -/
  waiting : Std.HashMap Name (List Expr) := {}
  /-- The constants in the hashed terms. -/
  used : Std.HashMap Name (Array Name) := {}
  rewriting : RState := {}
  /-- Constants over the step limit, hashed on their original terms. -/
  over : Std.HashSet Name := {}
  /-- The chosen orders, under the names of the class, its constructor, and its field. -/
  orders : Orders := {}
  /-- For every theorem, its statement with constants by name. -/
  statements : Std.HashMap Name H := {}

/-- The terms of a constant after the definitional rules, if there are any. -/
def termsOf (ctx : Ctx) (n : Name) : StateT State IO (List Expr) := do
  let some ci := ctx.env.find? n | throw <| IO.userError s!"{n} is not in the environment"
  let es ← originalTerms ctx.env ci
  if ctx.recipe.isEmpty then return es
  if let some es := (← get).waiting[n]? then return es
  let (out, rewriting) := rewriteTerms ctx (← get).rewriting es
  -- Rule O reads the head of an application, so annotations go even when the budget is spent.
  let result := out.getD <| if ctx.recipe.reorders then ((rewriteTerms { ctx with recipe := {} } {} es).1.getD es) else es
  modify fun s => { s with
    rewriting
    waiting := s.waiting.insert n result
    over := if out.isNone then s.over.insert n else s.over }
  return result

def usedConstants (es : List Expr) : Array Name :=
  es.foldl (fun acc e => e.getUsedConstants.foldl (·.push ·) acc) #[]

def usedIn (ctx : Ctx) (n : Name) : StateT State IO (Array Name) := do
  if let some used := (← get).used[n]? then return used
  let used := usedConstants (← termsOf ctx n)
  modify fun s => { s with used := s.used.insert n used }
  return used

/-- The operation class with this name, if it is one. -/
def operation? (ctx : Ctx) (cls : Name) : StateT State IO (Option Operation) := do
  let env := ctx.env
  let some (.inductInfo v) := env.find? cls | return none
  let some info := getStructureInfo? env cls | return none
  let ([ctor], #[fieldName]) := (v.ctors, info.fieldNames) | return none
  if v.all != [cls] || v.numIndices != 0 || v.numParams > 4 || !info.parentInfo.isEmpty || !isClassStructure env cls then return none
  let some field := info.fieldInfo.findSome? fun f => if f.fieldName == fieldName then some f.projFn else none | return none
  let [clsType, ctorType] ← termsOf ctx cls | return none
  let mut inner := ctorType
  for _ in [0:v.numParams] do
    let .forallE _ _ b _ := inner | return none
    inner := b
  let .forallE _ type result _ := inner | return none
  if type.getUsedConstants.contains cls then return none
  let mut explicit := #[]
  let mut numArgs := 0
  let mut rest := type
  while true do
    let .forallE _ _ b i := rest | break
    if i.isExplicit then explicit := explicit.push numArgs
    numArgs := numArgs + 1
    rest := b
  if explicit.size > 4 then return none
  let under (f : Expr) : Expr := go v.numParams ctorType f
  -- The kernel gives the sort of the field's type under the parameters. Zero means a proof.
  match Kernel.check env {} (under type) with
  | .ok (.sort l) => if l.normalize.isZero then return none
  | _ => return none
  let self := result.lowerLooseBVars 1 1
  let fieldType := under (.forallE fieldName self (type.liftLooseBVars 0 1) .instImplicit)
  return some { cls, ctor, field, levelParams := v.levelParams, numParams := v.numParams, numArgs, explicit, clsType, ctorType, fieldType }
where
  go : Nat → Expr → Expr → Expr
    | k + 1, .forallE n t b i, f => .forallE n t (go k b f) i
    | _, _, f => f

/-- Every hint must name an operation class and give two permutations that leave it
well-formed, and every named definition must exist. Runs before anything is hashed. -/
def validate (ctx : Ctx) : StateT State IO Unit := do
  for n in ctx.recipe.named do
    match ctx.env.find? n with
    | some (.defnInfo _) => pure ()
    | some _ => throw <| IO.userError s!"{n} is not a definition"
    | none => throw <| IO.userError s!"unknown declaration {n}"
  for hint in ctx.recipe.hints do
    if !ctx.env.contains hint.cls then throw <| IO.userError s!"unknown declaration {hint.cls}"
    let some op ← operation? ctx hint.cls | throw <| IO.userError s!"{hint.cls} is not an operation class"
    let some params := readPermutation op.numParams hint.params
      | throw <| IO.userError s!"`params` of {hint.cls} is not a permutation of 1 to {op.numParams}"
    let some args := readPermutation op.explicit.size hint.args
      | throw <| IO.userError s!"`args` of {hint.cls} is not a permutation of 1 to {op.explicit.size}"
    if (arrangeClass op op.clsType op.ctorType params.toArray (op.fullArgs args)).isNone then
      throw <| IO.userError s!"the order of {hint.cls} puts an argument before one that its type mentions"

def Order.entries (o : Order) : List (Name × Part × Order) :=
  [(o.op.cls, .cls, o), (o.op.ctor, .ctor, o), (o.op.field, .field, o)]

def forget (names : List Name) : StateT State IO Unit :=
  modify fun s => { s with waiting := names.foldl (·.erase ·) s.waiting }

def levelParamsOf (env : Environment) (n : Name) : List Name :=
  ((env.find? n).map (·.levelParams)).getD []

/-- Constants that must be hashed before this one. -/
def needs (ctx : Ctx) (n : Name) (role : Role) : StateT State IO (Array Name) := do
  match role with
  | .single => usedIn ctx n
  | .indType block _ =>
    return (← block.toArray.flatMapM (usedIn ctx)).filter (!block.contains ·)
  | .part block .. => return block.toArray
  | .unsafeGroup group _ =>
    return (← group.toArray.flatMapM (usedIn ctx)).filter (!group.contains ·)

/-- The terms that are hashed for a constant. The classes they mention already have an order. -/
unsafe def finalTerms (ctx : Ctx) (n : Name) : StateT State IO (List Expr) := do
  let es ← termsOf ctx n
  if !ctx.recipe.reorders then return es
  let es := arrangeTerms ctx.env (← get).orders es
  modify fun s => { s with used := s.used.insert n (usedConstants es) }
  return es

/-- Chooses the order of an operation class, and returns the terms and universe parameters
to hash it with. Its dependencies are hashed. -/
unsafe def chooseOrder (ctx : Ctx) (op : Operation) : StateT State IO (List Expr × List Name) := do
  let [clsType, ctorType] ← finalTerms ctx op.cls | throw <| IO.userError s!"{op.cls} has no constructor"
  let known := (← get).known
  let hint := ctx.recipe.hints.find? (·.cls == op.cls)
  let choices ← match hint with
    | some h =>
      let some params := readPermutation op.numParams h.params | throw <| IO.userError s!"bad hint for {op.cls}"
      let some args := readPermutation op.explicit.size h.args | throw <| IO.userError s!"bad hint for {op.cls}"
      pure [(params, args)]
    | none => pure <| (permutations op.numParams).flatMap fun p => op.argOrders.map fun a => (p, a)
  let mut best : Option (H × Order × Expr × Expr × List Name) := none
  for (p, a) in choices do
    let (params, args) := (p.toArray, op.fullArgs a)
    let some (type, ctor, levels) := arrangeClass op clsType ctorType params args | continue
    let names := (move levels op.levelParams.toArray).toList
    let h := (hashTerms { levelParams := names, inBlock := [op.cls], known } Tag.roleType [type, ctor]).h
    if best.all fun (g, _) => H.lt h g then best := some (h, { op, params, args, levels }, type, ctor, names)
  let some (_, o, type, ctor, names) := best | throw <| IO.userError s!"{op.cls} has no well-formed order"
  modify fun s => { s with orders := o.entries.foldl (fun m (n, x) => m.insert n x) s.orders }
  return ([type, ctor], names)

/-- Whether the recipe gives this class an order. -/
def ordered? (ctx : Ctx) (cls : Name) : StateT State IO (Option Operation) := do
  if ctx.recipe.order || ctx.recipe.hints.any (·.cls == cls) then operation? ctx cls else return none

unsafe def compute (ctx : Ctx) (n : Name) (ci : ConstantInfo) (role : Role) : StateT State IO Unit := do
  let env := ctx.env
  if ctx.statements then
    if let .thmInfo v := ci then
      let h := namedHash v.levelParams (← termsOf ctx n)
      modify fun s => { s with statements := s.statements.insert n h }
  let known := (← get).known
  let scope (names : List Name) : Scope := { levelParams := levelParamsOf env n, inBlock := names, known }
  match role with
  | .single =>
    let tag := match ci with
      | .thmInfo _ => Tag.thm
      | .defnInfo _ => Tag.defn
      | .axiomInfo _ => Tag.ax
      | .opaqueInfo _ => Tag.opq
      | _ => Tag.quot
    let r := hashTerms (scope []) tag (← finalTerms ctx n)
    modify fun s => { s with known := s.known.insert n r }
    forget [n]
  | .indType block _ =>
    let mut h := start Tag.block
    let mut sizes : List Nat := []
    for m in block do
      let some (.inductInfo v) := env.find? m | throw <| IO.userError s!"{m} is not an inductive type"
      let (es, levels) ← match ← ordered? ctx m with
        | some op => chooseOrder ctx op
        | none => pure (← finalTerms ctx m, levelParamsOf env n)
      let r := hashTerms { scope block with levelParams := levels } Tag.roleType es
      h := (h.word v.numParams.toUInt64).add r.h
      sizes := sizes ++ [r.size]
    let whole := h.done
    for ((m, i), size) in block.zipIdx.zip sizes do
      let r : R := ⟨(((start Tag.roleType).add whole).word i.toUInt64).done, size⟩
      modify fun s => { s with known := s.known.insert m r }
    modify fun s => { s with blocks := s.blocks.insert block.head! whole }
    forget block
  | .part block tag i j =>
    let some h := (← get).blocks[block.head!]? | throw <| IO.userError s!"block of {n} is not hashed"
    -- The size of a part is its own terms. It is computed when the row is written.
    let r : R := ⟨((((start tag).add h).word i.toUInt64).word j.toUInt64).done, 0⟩
    modify fun s => { s with known := s.known.insert n r }
  | .unsafeGroup group _ =>
    let mut h := start Tag.unsafeBlock
    let mut sizes : List Nat := []
    for m in group do
      let r := hashTerms { levelParams := levelParamsOf env m, inBlock := group, known } Tag.defn (← finalTerms ctx m)
      h := h.add r.h
      sizes := sizes ++ [r.size]
    let whole := h.done
    for ((m, i), size) in group.zipIdx.zip sizes do
      let r : R := ⟨(((start Tag.roleUnsafe).add whole).word i.toUInt64).done, size⟩
      modify fun s => { s with known := s.known.insert m r }
    forget group

/-- Depth-first over references, with an explicit stack. A cycle is an error. -/
unsafe def hashAll (ctx : Ctx) (names : Array Name) : StateT State IO Unit := do
  let mut open_ : Std.HashSet Name := {}
  let mut stack : Array Name := #[]
  for root in names do
    stack := stack.push root
    while h : stack.size > 0 do
      let n := stack[stack.size - 1]
      if (← get).known.contains n then
        stack := stack.pop
        continue
      let some ci := ctx.env.find? n | throw <| IO.userError s!"{n} is not in the environment"
      let role ← roleOf ctx.env n ci
      let known := (← get).known
      let missing := (← needs ctx n role).filter (!known.contains ·)
      if missing.isEmpty then
        compute ctx n ci role
        stack := stack.pop
      else
        if open_.contains n then throw <| IO.userError s!"reference cycle through {n}, waiting for {missing}"
        open_ := open_.insert n
        stack := stack ++ missing

/-! ## Auxiliary declarations -/

/-- Whether module `i` could see the bodies of the definitions of module `j`. -/
def seesBodiesOf (env : Environment) (i j : ModuleIdx) : Bool := Id.run do
  if i == j then return true
  let data := env.header.moduleData
  let some d := data[i]? | return false
  if !d.isModule then return true
  let mut seen : Std.HashSet ModuleIdx := {i}
  let mut todo := #[i]
  for _ in [0:data.size] do
    let some k := todo.back? | return false
    todo := todo.pop
    for imp in (data[k]?.map (·.imports)).getD #[] do
      if !imp.importAll then continue
      let some l := env.getModuleIdx? imp.module | continue
      if l == j then return true
      if !seen.contains l then
        seen := seen.insert l
        todo := todo.push l
  return false

/-- The rule of Batteries' `Lean.Environment.isAutoDecl` and its helper `seesBodiesOf`
(`Batteries/Linter/Basic.lean` at the Mathlib pin, Apache 2.0), restated over Lean core.
`tests/test_anonhash.py` compares this with the original. -/
partial def isAutoDecl (env : Environment) (decl : Name) : Bool := Id.run do
  let user := privateToUserName decl
  if user.hasMacroScopes || user.isInternal then return true
  if isReservedName env decl then return true
  if isPrivateName decl then
    if let some (f, _) := Lean.Meta.declFromEqLikeName env decl then
      if let (some i, some j) := (env.getModuleIdxFor? decl, env.getModuleIdxFor? f) then
        if seesBodiesOf env i j && (env.find? decl).any (·.type.find? (·.isConstOf f) |>.isSome) then
          return true
  if let .str n s := decl then
    if isAutoDecl env n then return true
    if s.startsWith "proof_" || s.startsWith "match_" || s.startsWith "unsafe_" || s.startsWith "grind_" then
      return true
    if env.isConstructor n && s ∈ ["injEq", "inj", "sizeOf_spec", "elim", "noConfusion"] then
      return true
    if let some (.inductInfo _) := env.find? n then
      if s.startsWith "brecOn_" || s.startsWith "below_" then return true
      if s ∈ [casesOnSuffix, recOnSuffix, brecOnSuffix, belowSuffix,
          "ndrec", "ndrecOn", "noConfusionType", "noConfusion", "ofNat", "toCtorIdx", "ctorIdx",
          "ctorElim", "ctorElimType"] then
        return true
      if (isSubobjectField? env n (.mkSimple s)).isSome then return true
    if let some (.inductInfo _) := env.find? (.str n "_functor") then
      if s == "functor_unfold" || s == casesOnSuffix || s == "mutual" then return true
      if env.isConstructor (.str (.str n "_functor") s) then return true
  return false

def kindOf (env : Environment) (n : Name) : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => if isStructure env n then "structure" else "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

def moduleOf (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | some i => (env.header.moduleNames[i.toNat]?.map (·.toString)).getD ""
  | none => ""

def dedup (xs : Array Nat) : Array Nat :=
  (xs.qsort (· < ·)).foldl (fun acc x => if acc.back? == some x then acc else acc.push x) #[]

unsafe def treeSize (e : Expr) : StateM (Std.HashMap Ptr Nat) Nat := do
  match e with
  | .mdata _ e => treeSize e
  | .app .. | .lam .. | .forallE .. | .letE .. | .proj .. =>
    if let some n := (← get)[Ptr.mk e]? then return n
    let mut n := 1
    for child in children e do
      n := n + (← treeSize child)
    modify (·.insert ⟨e⟩ n)
    return n
  | _ => return 1
where
  children : Expr → List Expr
    | .app f x => [f, x]
    | .lam _ t b _ | .forallE _ t b _ => [t, b]
    | .letE _ t v b _ => [t, v, b]
    | .proj _ _ x => [x]
    | _ => []

/-- Tree size of terms whose hash is not taken from the terms themselves. -/
unsafe def sizeOfTerms (es : List Expr) : Nat := Id.run do
  let mut cache : Std.HashMap Ptr Nat := {}
  let mut total := 0
  for e in es do
    let (n, c) := (treeSize e).run cache
    cache := c
    total := total + n
  return total

unsafe def load (modules : List String) : IO (Environment × Array Name) := do
  initSearchPath (← findSysroot)
  let imports := modules.toArray.map fun m => { module := m.toName : Import }
  -- No initializer of an imported module runs. The projection, structure, reducibility, and
  -- reserved-name lookups read imported entries and need none.
  let env ← importModules imports {} (trustLevel := 1024) (leakEnv := true) (loadExts := false)
  let names := env.constants.fold (init := #[]) fun acc n _ => acc.push (n.toString, n)
  return (env, (names.qsort fun x y => x.1 < y.1).map (·.2))

/-- The classes in `orders`, by name. -/
def orderRows (orders : Orders) : Array Order :=
  let found := orders.fold (init := #[]) fun acc _ (part, o) => if part == .cls then acc.push o else acc
  found.qsort fun x y => x.op.cls.toString < y.op.cls.toString

unsafe def run (recipe : Recipe) (statements : Bool) (out : System.FilePath) (modules : List String) : IO Unit := do
  let (env, names) ← load modules
  let ctx : Ctx := { env, recipe, statements }
  IO.eprintln s!"constants {names.size}"
  let (_, s) ← (do validate ctx; hashAll ctx names : StateT State IO Unit).run {}
  IO.eprintln s!"hashed {s.known.size}"
  let row : Std.HashMap Name Nat := Id.run do
    let mut m : Std.HashMap Name Nat := Std.HashMap.emptyWithCapacity names.size
    for h : i in [0:names.size] do m := m.insert names[i] i
    return m
  IO.FS.withFile out .write fun handle => do
    let mut s := s
    handle.putStrLn "name\tmodule\tkind\tprojection\tauxiliary\tsize\thash\tdeps"
    for n in names do
      let some ci := env.find? n | throw <| IO.userError s!"{n} is missing"
      let some r := s.known[n]? | throw <| IO.userError s!"{n} has no hash"
      let isPart := match ci with
        | .ctorInfo _ | .recInfo _ | .quotInfo _ => true
        | _ => false
      let proj := (env.getProjectionFnInfo? n).isSome
      let ((used, size), s') ← (do
        -- A part is hashed through its block, so its own terms are put in order here. The
        -- parts of an operation class itself stay: their declarations are the order.
        if (proj || isPart) && !(isOperationPart (← get).orders ci n) then discard <| finalTerms ctx n
        let used ← usedIn ctx n
        let size ← if proj || isPart then return (used, sizeOfTerms (← termsOf ctx n)) else pure r.size
        return (used, size) : StateT State IO _).run s
      s := { s' with waiting := {} }
      let own := match ci with
        | .inductInfo v => v.all
        | _ => [n]
      let deps := used.filter (!own.contains ·)
      let deps := dedup (deps.filterMap (row[·]?))
      let flag (b : Bool) := if b then "1" else "0"
      handle.putStrLn <| "\t".intercalate [n.toString, moduleOf env n, kindOf env n ci, flag proj,
        flag (isPart || isAutoDecl env n), toString size, r.h.hex, ",".intercalate (deps.toList.map toString)]
    let lines (xs : Array String) := xs.foldl (fun t x => t ++ x ++ "\n") ""
    IO.FS.writeFile (out.toString ++ ".over") (lines ((names.filter s.over.contains).map (·.toString)))
    if recipe.reorders then
      let list (p : Array Nat) := ",".intercalate (p.toList.map fun i => toString (i + 1))
      IO.FS.writeFile (out.toString ++ ".orders") <| lines <| #["name\tmoved\tparams\targs\tuniverses"] ++
        (orderRows s.orders).map fun o => "\t".intercalate
          [o.op.cls.toString, if o.moves then "1" else "0", list o.params, list o.args, list o.levels]
      let moved (n : Name) := match env.find? n with
        | some (.recInfo v) => v.all.any fun c => (s.orders[c]?).any (·.2.moves)
        | _ => false
      let users := names.filter fun n => !(env.find? n matches some (.recInfo _)) && ((s.used[n]?).getD #[]).any moved
      IO.FS.writeFile (out.toString ++ ".recursors") (lines (users.map (·.toString)))
    if statements then
      IO.FS.writeFile (out.toString ++ ".statements") <| lines <| names.filterMap fun n =>
        (s.statements[n]?).map fun h => s!"{n}\t{h.hex}"
where
  isOperationPart (orders : Orders) (ci : ConstantInfo) (n : Name) : Bool :=
    orders.contains n || match ci with
      | .recInfo v => v.all.any orders.contains
      | _ => false

/-! ## The kernel check of the rules -/

/-- Seconds before one constant counts as undecided. -/
def checkSeconds : Nat := 60

/-- Whether the kernel accepts the rewritten terms, and finds them equal to the originals. -/
def checkTerms (env : Environment) (pairs : List (Expr × Expr)) : String := Id.run do
  let mut changed := false
  for (a, b) in pairs do
    if a == b then continue
    changed := true
    if let .error e := Kernel.check env {} b then
      -- The checker refuses every term that mentions an unsafe constant, rewritten or not.
      if (Kernel.check env {} a).toOption.isNone then return "original rejected too"
      return s!"ill-typed: {describe e}"
    match Kernel.isDefEq env {} a b with
    | .ok true => pure ()
    | .ok false => return "not equal"
    | .error e => return s!"error: {describe e}"
  return if changed then "equal" else "unchanged"
where
  describe : Kernel.Exception → String
    | .deterministicTimeout => "timeout"
    | .excessiveMemory => "memory"
    | .deepRecursion => "recursion"
    | .interrupted => "interrupted"
    | .appTypeMismatch .. => "application type mismatch"
    | .unknownConstant _ c => s!"unknown constant {c}"
    | _ => "other"

/-- Gives every operation class its order. An order needs the hashes below its class, and
nothing else is hashed. -/
unsafe def orderAll (ctx : Ctx) (names : Array Name) : IO State := do
  if !ctx.recipe.reorders then return {}
  let ((), s) ← (do
    validate ctx
    let mut ops := #[]
    for n in names do
      if isClassStructure ctx.env n then
        if (← ordered? ctx n).isSome then ops := ops.push n
    hashAll ctx ops : StateT State IO Unit).run {}
  return s

/-- Checks constants on a few threads. One that runs too long is left behind, and the
process ends without waiting for it. -/
unsafe def check (recipe : Recipe) (list out : System.FilePath) (modules : List String) : IO Unit := do
  let (env, names) ← load modules
  let ctx : Ctx := { env, recipe }
  let wanted := Std.HashSet.ofList ((← IO.FS.lines list).toList.filter (· != ""))
  let todo := names.filter fun n => wanted.contains n.toString
  if todo.size != wanted.size then throw <| IO.userError s!"{wanted.size} names, {todo.size} found"
  let mut s ← orderAll ctx names
  let orders := s.orders
  let mut running : Array (Name × Nat × Task (Except IO.Error String)) := #[]
  let mut lines : Array String := #[]
  let mut next := 0
  while next < todo.size || !running.isEmpty do
    let now ← IO.monoMsNow
    let mut still := #[]
    for (n, began, task) in running do
      if ← IO.hasFinished task then
        let verdict := match task.get with
          | .ok v => v
          | .error e => s!"error: {e}"
        lines := lines.push s!"{n}\t{verdict}"
      else if now - began > 1000 * checkSeconds then
        lines := lines.push (s!"{n}\tundecided" ++ if recipe.reorders then "\tundecided" else "")
      else still := still.push (n, began, task)
    running := still
    if next < todo.size && running.size < 4 then
      let n := todo[next]!
      next := next + 1
      let some ci := env.find? n | throw <| IO.userError s!"{n} is missing"
      let before ← originalTerms env ci
      let (after, s') ← (do let es ← termsOf ctx n; forget [n]; return es : StateT State IO _).run s
      s := s'
      let task ← IO.asTask (prio := .dedicated) do
        let verdict := checkTerms env (before.zip after)
        let verdict := if !recipe.reorders then verdict
          else if isPartOf orders n then verdict ++ "\tdeclares an order"
          else verdict ++ "\t" ++ undoes env orders ci.levelParams after (arrangeTerms env orders after)
        -- Forces the verdict on this thread.
        if verdict.isEmpty then throw <| IO.userError "no verdict"
        return verdict
      running := running.push (n, ← IO.monoMsNow, task)
    else IO.sleep 2
  let header := if recipe.reorders then "name\tverdict\torder" else "name\tverdict"
  IO.FS.writeFile out ("\n".intercalate (header :: lines.toList) ++ "\n")
  (← IO.getStderr).flush
  IO.Process.exit 0
where
  isPartOf (orders : Orders) (n : Name) : Bool := orders.contains n

/-- The program. `HashMain.lean` calls it. -/
unsafe def cli (args : List String) : IO UInt32 := do
  let (recipe, args) ← match args with
    | "--recipe" :: file :: rest => match Recipe.parse (← IO.FS.readFile file) with
      | .ok recipe => pure (recipe, rest)
      | .error e => throw <| IO.userError s!"{file}: {e}"
    | _ => pure ({}, args)
  let (statements, args) := match args with
    | "--statements" :: rest => (true, rest)
    | _ => (false, args)
  match args with
  | "--check" :: list :: out :: m :: ms =>
    check recipe list out (m :: ms)
    return 0
  | out :: m :: ms =>
    run recipe statements out (m :: ms)
    return 0
  | _ =>
    IO.eprintln "usage: anonymous-hash [--recipe <file>] [--statements | --check <names.txt>] <out.tsv> <module> [<module> ...]"
    return 2

end Consilean.AnonymousHash
