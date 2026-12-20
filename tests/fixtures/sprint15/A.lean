module

public import Mathlib.Order.Defs.PartialOrder

/-! Planted cases for H15. `Low` and `High` are duals. `Wide` is neither's, by its type. -/

@[expose] public section

namespace ConsileanPlanted

variable {α : Type*}

def Low [LE α] (a b : α) : Prop := ∀ c, c ≤ a → c ≤ b

def High [LE α] (a b : α) : Prop := ∀ c, a ≤ c → b ≤ c

def Wide [LE α] (a : α) : Prop := ∀ c, c ≤ a

theorem low_refl [LE α] (a : α) : Low a a := fun _ h => h

/-- The dual of `low_refl`, written by hand. -/
@[simp]
theorem high_refl [LE α] (a : α) : High a a := fun _ h => h

theorem low_trans [LE α] {a b c : α} (h : Low a b) (k : Low b c) : Low a c := fun d hd => k d (h d hd)

-- The same statement as the dual of `low_trans`, with the two hypotheses exchanged.
theorem high_trans [LE α] {a b c : α} (k : High b c) (h : High a b) : High a c := fun d hd => k d (h d hd)

end ConsileanPlanted
