import Mathlib.Algebra.Ring.Defs
import Mathlib.Order.Defs.PartialOrder

/-! Definitions for the gates of the H6 amendment. Pairs under `Differ` must not collide.
The terms under `Unfold` state what rule `U` relies on. -/

namespace Differ

variable {R : Type*} [CommRing R] {P : Type*} [Preorder P]

def sub₁ (a b : R) : R := a - b
def sub₂ (a b : R) : R := b - a

def op₁ (a b : R) : R := a + b
def op₂ (a b : R) : R := a * b

def unit₁ (a : R) : Prop := a + 0 = a
def unit₂ (a : R) : Prop := a + 1 = a

def nat₁ (n : ℕ) : ℕ := n + 0
def nat₂ (n : ℕ) : ℕ := n + 1

def le₁ (a b : P) : Prop := a ≤ b
def le₂ (a b : P) : Prop := b ≤ a

end Differ

namespace Unfold

variable {M : Type*}

example [Monoid M] (a : M) (n : ℕ) : a ^ n = NPow.npow n a := by with_reducible_and_instances rfl
example [AddMonoid M] (a : M) (n : ℕ) : n • a = NSMul.nsmul n a := by with_reducible_and_instances rfl
example [One M] : (1 : M) = One.one := by with_reducible_and_instances rfl
example [Zero M] : (0 : M) = Zero.zero := by with_reducible_and_instances rfl

end Unfold
