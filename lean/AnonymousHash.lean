import Lean

/-!
# Anonymous content hash

    anonymous-hash [--recipe U,P,E] <out.tsv> <module> [<module> ...]
    anonymous-hash [--recipe U,P,E] --check <names.txt> <out.tsv> <module> [<module> ...]

Imports the modules, hashes every constant of the environment over its elaborated
terms, and writes one TSV row per constant. The definition is the H5 amendment in
`docs/PREREGISTRATION.md`. No constant, namespace, field, or binder name enters a
hash. Lean core only, so it compiles without Mathlib.

With a recipe, terms are rewritten by the rules of the H6 amendments before they are
hashed. Without one, the hash is that of H5. Constants over the step limit are listed in
`<out.tsv>.over`. `--check` hashes nothing: it asks the kernel whether the rewritten terms
of the listed constants are definitionally equal to the originals.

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

structure Recipe where
  /-- `U`: a class projection of an instance that unfolds to a constructor becomes the field. -/
  unfold : Bool := false
  /-- `P`: a chain of parent projections becomes the preferred chain with the same ends. -/
  path : Bool := false
  /-- `E`: `optParam α v` and `autoParam α t` become `α`. -/
  erase : Bool := false

def Recipe.isEmpty (r : Recipe) : Bool := !(r.unfold || r.path || r.erase)

def Recipe.parse (s : String) : Except String Recipe := do
  let mut r : Recipe := {}
  for word in (s.splitOn ",").filter (· != "") do
    match word with
    | "U" => r := { r with unfold := true }
    | "P" => r := { r with path := true }
    | "E" => r := { r with erase := true }
    | _ => throw s!"unknown rule {word}"
  return r

/-- Unfolding steps one constant may take. -/
def stepLimit : Nat := 100000

structure Ctx where
  env : Environment
  recipe : Recipe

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

mutual

/-- Rewrites every subterm until no rule applies. -/
partial def rewrite (e : Expr) : RM Expr := do
  match e with
  | .mdata _ b => rewrite b
  | .bvar _ | .sort _ | .lit _ | .fvar _ | .mvar _ | .const .. => return e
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
  let { env, recipe } ← read
  let args := e.getAppArgs
  match e.getAppFn with
  | .const n _ =>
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
  let { env, recipe } ← read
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

/-- The terms that are hashed for a constant: after the recipe, if there is one. -/
def termsOf (ctx : Ctx) (n : Name) : StateT State IO (List Expr) := do
  let some ci := ctx.env.find? n | throw <| IO.userError s!"{n} is not in the environment"
  let es ← originalTerms ctx.env ci
  if ctx.recipe.isEmpty then return es
  if let some es := (← get).waiting[n]? then return es
  let (out, rewriting) := rewriteTerms ctx (← get).rewriting es
  let result := out.getD es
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

unsafe def compute (ctx : Ctx) (n : Name) (ci : ConstantInfo) (role : Role) : StateT State IO Unit := do
  let env := ctx.env
  let known := (← get).known
  let scope (names : List Name) : Scope := ⟨levelParamsOf env n, names, known⟩
  match role with
  | .single =>
    let tag := match ci with
      | .thmInfo _ => Tag.thm
      | .defnInfo _ => Tag.defn
      | .axiomInfo _ => Tag.ax
      | .opaqueInfo _ => Tag.opq
      | _ => Tag.quot
    let r := hashTerms (scope []) tag (← termsOf ctx n)
    modify fun s => { s with known := s.known.insert n r }
    forget [n]
  | .indType block _ =>
    let mut h := start Tag.block
    let mut sizes : List Nat := []
    for m in block do
      let some (.inductInfo v) := env.find? m | throw <| IO.userError s!"{m} is not an inductive type"
      let r := hashTerms (scope block) Tag.roleType (← termsOf ctx m)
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
      let r := hashTerms ⟨levelParamsOf env m, group, known⟩ Tag.defn (← termsOf ctx m)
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

unsafe def run (recipe : Recipe) (out : System.FilePath) (modules : List String) : IO Unit := do
  let (env, names) ← load modules
  let ctx : Ctx := { env, recipe }
  IO.eprintln s!"constants {names.size}"
  let (_, s) ← (hashAll ctx names).run {}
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
    let over := names.filter s.over.contains
    IO.FS.writeFile (out.toString ++ ".over") (over.foldl (fun t n => t ++ n.toString ++ "\n") "")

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

/-- Checks constants on a few threads. One that runs too long is left behind, and the
process ends without waiting for it. -/
unsafe def check (recipe : Recipe) (list out : System.FilePath) (modules : List String) : IO Unit := do
  let (env, names) ← load modules
  let ctx : Ctx := { env, recipe }
  let wanted := Std.HashSet.ofList ((← IO.FS.lines list).toList.filter (· != ""))
  let todo := names.filter fun n => wanted.contains n.toString
  if todo.size != wanted.size then throw <| IO.userError s!"{wanted.size} names, {todo.size} found"
  let mut s : State := {}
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
      else if now - began > 1000 * checkSeconds then lines := lines.push s!"{n}\tundecided"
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
        -- Forces the verdict on this thread.
        if verdict.isEmpty then throw <| IO.userError "no verdict"
        return verdict
      running := running.push (n, ← IO.monoMsNow, task)
    else IO.sleep 2
  IO.FS.writeFile out ("\n".intercalate ("name\tverdict" :: lines.toList) ++ "\n")
  (← IO.getStderr).flush
  IO.Process.exit 0

end Consilean.AnonymousHash

open Consilean.AnonymousHash in
unsafe def main (args : List String) : IO UInt32 := do
  let (recipe, args) ← match args with
    | "--recipe" :: r :: rest => match Recipe.parse r with
      | .ok recipe => pure (recipe, rest)
      | .error e => throw <| IO.userError e
    | _ => pure ({}, args)
  match args with
  | "--check" :: list :: out :: m :: ms =>
    check recipe list out (m :: ms)
    return 0
  | out :: m :: ms =>
    run recipe out (m :: ms)
    return 0
  | _ =>
    IO.eprintln "usage: anonymous-hash [--recipe U,P,E] [--check <names.txt>] <out.tsv> <module> [<module> ...]"
    return 2
