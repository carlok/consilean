/-! Declarations for the renaming test with a recipe. Core Lean only. A class hierarchy
with a diamond, instances that unfold, and default values, so every rule applies. -/

universe u

namespace Outer

class Base (carrier : Type u) where
  point : carrier
class Join (carrier : Type u) where
  join : carrier → carrier → carrier
class Left (carrier : Type u) extends Base carrier, Join carrier where
  leftLaw : ∀ first : carrier, join point first = first
class Right (carrier : Type u) extends Base carrier, Join carrier where
  rightLaw : ∀ first : carrier, join first point = first
class Both (carrier : Type u) extends Left carrier, Right carrier where
  size : Nat := 3
class Full (carrier : Type u) extends Right carrier, Both carrier where
  fullLaw : ∀ first : carrier, join first first = first

class Scale (carrier : Type u) where
  scale : Nat → carrier → carrier
instance scaleOfJoin {carrier : Type u} [Join carrier] : Scale carrier := ⟨fun _ first => Join.join first first⟩

def viaLeft {carrier : Type u} [Left carrier] (first : carrier) : carrier := Join.join first Base.point
def viaRight {carrier : Type u} [Right carrier] (first : carrier) : carrier := Join.join first Base.point
theorem useLeft {carrier : Type u} [Full carrier] (first : carrier) : viaLeft first = Join.join first Base.point := rfl
theorem useRight {carrier : Type u} [Full carrier] (first : carrier) : viaRight first = Join.join first Base.point := rfl
def scaled {carrier : Type u} [Full carrier] (first : carrier) : carrier := Scale.scale 2 first
def defaulted (first : Nat) (second : Nat := 5) : Nat := first + second

inductive Single where
  | only
instance singleBoth : Both Single where
  point := .only
  join := fun _ _ => .only
  leftLaw := fun | .only => rfl
  rightLaw := fun | .only => rfl
def singleScaled (first : Single) : Single := Scale.scale 2 first

end Outer
