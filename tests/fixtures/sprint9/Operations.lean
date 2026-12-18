/-! Declarations for the tests of rule O. Core Lean only. `Act` and `Power` are one
operation with its parameters and arguments in opposite orders, so one of them moves.
Each `…One` should meet its `…Two`. -/

universe u v

namespace Outer

class Act (scalar : Type u) (carrier : Type v) where
  act : scalar → carrier → carrier
class Power (carrier : Type u) (scalar : Type v) where
  power : carrier → scalar → carrier
class Pick (index : Type u) (family : index → Type v) where
  pick : (one : index) → family one → family one
class Combine (carrier : Type u) where
  combine : carrier → carrier → carrier

def applyOne {scalar : Type u} {carrier : Type v} [Act scalar carrier] (first : scalar) (second : carrier) : carrier :=
  Act.act first second
def applyTwo {scalar : Type u} {carrier : Type v} [Power carrier scalar] (first : scalar) (second : carrier) : carrier :=
  Power.power second first

def partialOne {scalar : Type u} {carrier : Type v} [Act scalar carrier] (first : scalar) : carrier → carrier :=
  Act.act first
def partialTwo {scalar : Type u} {carrier : Type v} [Power carrier scalar] (first : scalar) : carrier → carrier :=
  fun second => Power.power second first

def capturedOne {scalar : Type u} {carrier : Type v} [Act scalar carrier] (outer : scalar) : Act Nat carrier :=
  ⟨fun _ second => Act.act outer second⟩
def capturedTwo {scalar : Type u} {carrier : Type v} [Power carrier scalar] (outer : scalar) : Power carrier Nat :=
  ⟨fun second _ => Power.power second outer⟩

def givenOne {scalar : Type u} {carrier : Type v} (give : scalar → carrier → carrier) : Act scalar carrier :=
  ⟨give⟩
def givenTwo {scalar : Type u} {carrier : Type v} (give : scalar → carrier → carrier) : Power carrier scalar :=
  ⟨fun second first => give first second⟩

theorem lawOne {scalar : Type u} {carrier : Type v} [Act scalar carrier] (first : scalar) (second : carrier) :
    applyOne first second = Act.act first second := rfl
theorem lawTwo {scalar : Type u} {carrier : Type v} [Power carrier scalar] (first : scalar) (second : carrier) :
    applyTwo first second = Power.power second first := rfl

def selfOne {carrier : Type u} [Power carrier carrier] (first second : carrier) : carrier := Power.power first second
def selfTwo {carrier : Type u} [Power carrier carrier] (first second : carrier) : carrier := Power.power second first

def picked {index : Type u} {family : index → Type v} [Pick index family] (one : index) (item : family one) : family one :=
  Pick.pick one item
def both {carrier : Type u} [Combine carrier] [Power carrier Nat] (first : carrier) : carrier :=
  Combine.combine (Power.power first 2) first

end Outer
