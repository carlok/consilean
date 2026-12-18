import Lean

/-!
# Anonymous content hash

    anonymous-hash <out.tsv> <module> [<module> ...]

Imports the modules, hashes every constant of the environment over its elaborated
terms, and writes one TSV row per constant. The definition is the H5 amendment in
`docs/PREREGISTRATION.md`. No constant, namespace, field, or binder name enters a
hash. Lean core only, so it compiles without Mathlib.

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

/-- Types and constructor types of a block, in order. -/
def blockTerms (env : Environment) (block : List Name) : IO (List (Nat × List Expr)) :=
  block.mapM fun n => do
    let some (.inductInfo v) := env.find? n | throw <| IO.userError s!"{n} is not an inductive type"
    let ctors ← v.ctors.mapM fun c => do
      let some ci := env.find? c | throw <| IO.userError s!"constructor {c} is missing"
      return ci.type
    return (v.numParams, v.type :: ctors)

def termsOf (env : Environment) (n : Name) (ci : ConstantInfo) : IO (List Expr) := do
  match ci with
  | .inductInfo _ =>
    let parts ← blockTerms env [n]
    return parts.flatMap (·.2)
  | _ => return terms ci

structure State where
  known : Std.HashMap Name R := {}
  /-- The hash of a block, keyed by its first member. -/
  blocks : Std.HashMap Name H := {}

def usedConstants (es : List Expr) : Array Name :=
  es.foldl (fun acc e => e.getUsedConstants.foldl (·.push ·) acc) #[]

def levelParamsOf (env : Environment) (n : Name) : List Name :=
  ((env.find? n).map (·.levelParams)).getD []

/-- Constants that must be hashed before this one. -/
def needs (env : Environment) (n : Name) (ci : ConstantInfo) (role : Role) : IO (Array Name) := do
  match role with
  | .single => return usedConstants (terms ci)
  | .indType block _ =>
    let parts ← blockTerms env block
    return (usedConstants (parts.flatMap (·.2))).filter (!block.contains ·)
  | .part block .. => return block.toArray
  | .unsafeGroup group _ =>
    let es ← group.mapM fun m => do
      let some c := env.find? m | throw <| IO.userError s!"{m} is missing from the group of {n}"
      return terms c
    return (usedConstants es.flatten).filter (!group.contains ·)

unsafe def compute (env : Environment) (s : State) (n : Name) (ci : ConstantInfo) (role : Role) : IO State := do
  let scope (names : List Name) : Scope := ⟨levelParamsOf env n, names, s.known⟩
  match role with
  | .single =>
    let tag := match ci with
      | .thmInfo _ => Tag.thm
      | .defnInfo _ => Tag.defn
      | .axiomInfo _ => Tag.ax
      | .opaqueInfo _ => Tag.opq
      | _ => Tag.quot
    return { s with known := s.known.insert n (hashTerms (scope []) tag (terms ci)) }
  | .indType block _ =>
    let mut h := start Tag.block
    let mut sizes : List Nat := []
    for (params, es) in ← blockTerms env block do
      let r := hashTerms (scope block) Tag.roleType es
      h := (h.word params.toUInt64).add r.h
      sizes := sizes ++ [r.size]
    let whole := h.done
    let mut known := s.known
    for (m, i, size) in (block.zipIdx.zip sizes).map fun ((m, i), z) => (m, i, z) do
      known := known.insert m ⟨(((start Tag.roleType).add whole).word i.toUInt64).done, size⟩
    return { known, blocks := s.blocks.insert block.head! whole }
  | .part block tag i j =>
    let some h := s.blocks[block.head!]? | throw <| IO.userError s!"block of {n} is not hashed"
    -- The size of a part is its own terms. It is computed when the row is written.
    return { s with known := s.known.insert n ⟨((((start tag).add h).word i.toUInt64).word j.toUInt64).done, 0⟩ }
  | .unsafeGroup group _ =>
    let mut h := start Tag.unsafeBlock
    let mut sizes : List Nat := []
    for m in group do
      let some c := env.find? m | throw <| IO.userError s!"{m} is missing"
      let r := hashTerms ⟨c.levelParams, group, s.known⟩ Tag.defn (terms c)
      h := h.add r.h
      sizes := sizes ++ [r.size]
    let whole := h.done
    let mut known := s.known
    for ((m, i), size) in group.zipIdx.zip sizes do
      known := known.insert m ⟨(((start Tag.roleUnsafe).add whole).word i.toUInt64).done, size⟩
    return { s with known }

/-- Depth-first over references, with an explicit stack. A cycle is an error. -/
unsafe def hashAll (env : Environment) (names : Array Name) : IO State := do
  let mut s : State := {}
  let mut open_ : Std.HashSet Name := {}
  let mut stack : Array Name := #[]
  for root in names do
    stack := stack.push root
    while h : stack.size > 0 do
      let n := stack[stack.size - 1]
      if s.known.contains n then
        stack := stack.pop
        continue
      let some ci := env.find? n | throw <| IO.userError s!"{n} is not in the environment"
      let role ← roleOf env n ci
      let missing := (← needs env n ci role).filter (!s.known.contains ·)
      if missing.isEmpty then
        s ← compute env s n ci role
        stack := stack.pop
      else
        if open_.contains n then throw <| IO.userError s!"reference cycle through {n}, waiting for {missing}"
        open_ := open_.insert n
        stack := stack ++ missing
  return s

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

unsafe def run (out : System.FilePath) (modules : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let imports := modules.toArray.map fun m => { module := m.toName : Import }
  -- No initializer of an imported module runs. The projection, structure, and
  -- reserved-name lookups below read imported entries and need none.
  let env ← importModules imports {} (trustLevel := 1024) (leakEnv := true) (loadExts := false)
  let names := env.constants.fold (init := #[]) fun acc n _ => acc.push (n.toString, n)
  let names := (names.qsort fun x y => x.1 < y.1).map (·.2)
  IO.eprintln s!"constants {names.size}"
  let s ← hashAll env names
  IO.eprintln s!"hashed {s.known.size}"
  let row : Std.HashMap Name Nat := Id.run do
    let mut m : Std.HashMap Name Nat := Std.HashMap.emptyWithCapacity names.size
    for h : i in [0:names.size] do m := m.insert names[i] i
    return m
  IO.FS.withFile out .write fun handle => do
    handle.putStrLn "name\tmodule\tkind\tprojection\tauxiliary\tsize\thash\tdeps"
    for n in names do
      let some ci := env.find? n | throw <| IO.userError s!"{n} is missing"
      let some r := s.known[n]? | throw <| IO.userError s!"{n} has no hash"
      let es ← termsOf env n ci
      let own := match ci with
        | .inductInfo v => v.all
        | _ => [n]
      let deps := (usedConstants es).filter (!own.contains ·)
      let deps := dedup (deps.filterMap (row[·]?))
      let isPart := match ci with
        | .ctorInfo _ | .recInfo _ | .quotInfo _ => true
        | _ => false
      let proj := (env.getProjectionFnInfo? n).isSome
      let size := if proj || isPart then sizeOfTerms es else r.size
      let flag (b : Bool) := if b then "1" else "0"
      handle.putStrLn <| "\t".intercalate [n.toString, moduleOf env n, kindOf env n ci, flag proj,
        flag (isPart || isAutoDecl env n), toString size, r.h.hex, ",".intercalate (deps.toList.map toString)]

end Consilean.AnonymousHash

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | out :: m :: ms =>
    Consilean.AnonymousHash.run out (m :: ms)
    return 0
  | _ =>
    IO.eprintln "usage: anonymous-hash <out.tsv> <module> [<module> ...]"
    return 2
