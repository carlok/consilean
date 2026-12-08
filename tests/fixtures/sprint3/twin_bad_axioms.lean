import LeanFrontier.NumberTheory.MarkovTree.QuadraticResidue
import LeanFrontier.NumberTheory.MarkovTree.ModularRoot

/-! Negative control. A declared axiom, `sorry`, `native_decide`, a `def`, and a
transfer that uses a Mathlib lemma. -/

namespace Consilean

axiom cheat : False

def helper : ℕ := 3

theorem uses_sorry : (2 : ℕ) + 2 = 5 := by sorry

theorem uses_native : (2 : ZMod 3) = 2 := by native_decide

theorem to_right :
    (type_of% @LeanFrontier.MarkovTree.isSquare_neg_one_mod_markovNumber) →
      (type_of% @LeanFrontier.MarkovTree.exists_sq_modEq_neg_one_markovNumber) :=
  fun _ _ => ⟨0, ((Int.ModEq.refl (-1)).trans cheat.elim).symm⟩

end Consilean
