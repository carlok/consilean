import Mathlib.Algebra.Group.Defs

/-! Definitions for the gates of the H7 amendment. Pairs under `Differ` must not collide. -/

namespace Differ

def pow₁ {α : Type*} [Pow α α] (a b : α) : α := a ^ b
def pow₂ {α : Type*} [Pow α α] (a b : α) : α := b ^ a

def smul₁ {α : Type*} [SMul α α] (a b : α) : α := a • b
def smul₂ {α : Type*} [SMul α α] (a b : α) : α := b • a

end Differ
