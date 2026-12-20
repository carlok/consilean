module

public import Mathlib.ConsileanPlanted.A

/-! Uses of the planted cases in a later file. -/

public section

namespace ConsileanPlanted

variable {α : Type*}

theorem uses_refl [LE α] (a : α) : High a a := by simp

theorem uses_trans [LE α] {a b c : α} (k : High b c) (h : High a b) : High a c := high_trans k h

theorem lost [LE α] (a : α) : Low a a := low_refl a

end ConsileanPlanted
