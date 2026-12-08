import LeanFrontier.NumberTheory.MarkovTree.QuadraticResidue
import LeanFrontier.NumberTheory.MarkovTree.ModularRoot

/-! Positive control. The √−1 twin through the seed bridge `lean/IsSquareModEq.lean`.
Distance 2, so it is not an H1 pair. It must be accepted as `equivalence`. -/

namespace Consilean

theorem bridge (m : ℤ) :
    IsSquare (-1 : ZMod m.natAbs) ↔ ∃ r : ℤ, r ^ 2 ≡ -1 [ZMOD m] := by
  simp only [IsSquare, ZMod.exists, pow_two]
  refine exists_congr fun r => ?_
  rw [← Int.cast_mul, eq_comm]
  rw [show (-1 : ZMod m.natAbs) = ↑(-1 : ℤ) by simp, ZMod.intCast_eq_intCast_iff]
  simp [Int.ModEq]

theorem refute_left : ¬ ∀ m : ℤ, IsSquare (-1 : ZMod m.natAbs) := by
  intro h
  have h3 : IsSquare (-1 : ZMod 3) := h 3
  revert h3
  decide

theorem refute_right : ¬ ∀ m : ℤ, ∃ r : ℤ, r ^ 2 ≡ -1 [ZMOD m] :=
  fun h => refute_left fun m => (bridge m).mpr (h m)

theorem to_right :
    (type_of% @LeanFrontier.MarkovTree.isSquare_neg_one_mod_markovNumber) →
      (type_of% @LeanFrontier.MarkovTree.exists_sq_modEq_neg_one_markovNumber) :=
  fun h n => (bridge n.markovNumber).mp (h n)

theorem to_left :
    (type_of% @LeanFrontier.MarkovTree.exists_sq_modEq_neg_one_markovNumber) →
      (type_of% @LeanFrontier.MarkovTree.isSquare_neg_one_mod_markovNumber) :=
  fun h n => (bridge n.markovNumber).mpr (h n)

end Consilean
