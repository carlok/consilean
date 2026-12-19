import Mathlib.Order.Basic
import Mathlib.Order.BoundedOrder.Basic

/-! Planted cases for Sprint 14. `High` and `Low` are dual. `Slack` has the type of `Low` and
another value. `Wide` has another type. Nothing here has an entry. -/

namespace Dualized

variable {α : Type*}

def High [LE α] (a : α) : Prop := ∀ b : α, b ≤ a
def Low [LE α] (a : α) : Prop := ∀ b : α, a ≤ b

def Tall [LE α] (a : α) : Prop := ∀ b c : α, b ≤ a ∧ c ≤ a
def Slack [LE α] (_ : α) : Prop := True
def Broad [LE α] (a : α) : Prop := ∀ b : α, b ≤ a ∨ a ≤ b
def Wide [LE α] (a _c : α) : Prop := ∀ b : α, a ≤ b

/-- Regenerated. -/
theorem high_le [LE α] {a : α} (h : High a) (b : α) : b ≤ a := h b
/-- The twin takes its arguments in another order. -/
theorem low_le [LE α] {a : α} (b : α) (h : Low a) : a ≤ b := h b

/-- Regenerated once `high_le` has its dual, and not alone. -/
theorem high_unique [PartialOrder α] {a b : α} (h : High a) (k : High b) : a = b := le_antisymm (high_le k a) (high_le h b)
theorem low_unique [PartialOrder α] {a b : α} (h : Low a) (k : Low b) : a = b := le_antisymm (low_le b h) (low_le a k)

/-- The twin says less. -/
theorem high_trans [Preorder α] {a b : α} (h : High a) (k : a ≤ b) : High b := fun c => (h c).trans k
theorem low_trans [Preorder α] {a b : α} (h : Low a) (k : b ≤ a) (_ : Low b) : Low b := fun c => k.trans (h c)

/-- About a link whose value is wrong: it is accepted, and the theorem does not follow. -/
theorem tall_le [LE α] {a : α} (h : Tall a) (b : α) : b ≤ a := (h b b).1
theorem slack_le [LE α] {a : α} (_ : Slack a) (b : α) (k : a ≤ b) : a ≤ b := k

/-- No twin. -/
theorem high_top [LE α] [OrderTop α] : High (⊤ : α) := fun _ => le_top

end Dualized
