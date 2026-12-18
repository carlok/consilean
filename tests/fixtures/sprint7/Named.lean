/-! Declarations for the renaming test of the anonymous hash. Core Lean only.
No `deriving Repr` and no syntax: both put names into string literals. -/

universe u v

namespace Outer

class Combine (carrier : Type u) where
  combine : carrier → carrier → carrier

class Assoc (carrier : Type u) extends Combine carrier where
  assoc : ∀ first second third : carrier,
    combine (combine first second) third = combine first (combine second third)

structure Packed (left : Type u) (right : Type v) where
  fst : left
  snd : right
  count : Nat := 3

inductive Chain (item : Type u) : Nat → Type u where
  | stop : Chain item 0
  | link {len : Nat} (head : item) (rest : Chain item len) : Chain item (len + 1)

inductive Rose (item : Type u) where
  | node (label : item) (kids : List (Rose item))

mutual
inductive Ping where
  | base
  | fromPong (inner : Pong)
inductive Pong where
  | fromPing (inner : Ping)
end

def double (value : Nat) : Nat := value + value

def length {item : Type u} {len : Nat} : Chain item len → Nat
  | .stop => 0
  | .link _ rest => length rest + 1

mutual
def pingSize : Ping → Nat
  | .base => 1
  | .fromPong inner => pongSize inner + 1
def pongSize : Pong → Nat
  | .fromPing inner => pingSize inner + 1
end

def explicitId (item : Type u) (value : item) : item := value
def implicitId {item : Type u} (value : item) : item := value
def three : Nat := 3
def four : Nat := 4

instance natCombine : Combine Nat := ⟨fun first second => first + second⟩

private def hidden (value : Nat) : Nat := double (double value)

theorem double_eq (value : Nat) : double value = value + value := rfl
theorem use_combine {carrier : Type u} [Assoc carrier] (first second : carrier) :
    Combine.combine first second = Combine.combine first second := rfl

axiom assumed : ∀ value : Nat, double value = double value
opaque sealed : Nat → Nat

unsafe def spin (value : Nat) : Nat := spin (value + 1)
partial def search (value : Nat) : Nat := if value > 10 then value else search (value + 1)

end Outer
