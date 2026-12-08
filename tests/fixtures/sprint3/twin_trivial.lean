import LeanFrontier.NumberTheory.MarkovTree.QuadraticResidue
import LeanFrontier.NumberTheory.MarkovTree.ModularRoot

/-! Negative control. Two closed theorems imply each other by citation.
The bridge cites both endpoints and contains them as closed propositions. -/

namespace Consilean

theorem bridge (m : ℤ) :
    (type_of% @LeanFrontier.MarkovTree.isSquare_neg_one_mod_markovNumber) ↔
      (type_of% @LeanFrontier.MarkovTree.exists_sq_modEq_neg_one_markovNumber) :=
  ⟨fun _ => @LeanFrontier.MarkovTree.exists_sq_modEq_neg_one_markovNumber,
   fun _ => @LeanFrontier.MarkovTree.isSquare_neg_one_mod_markovNumber⟩

theorem to_right :
    (type_of% @LeanFrontier.MarkovTree.isSquare_neg_one_mod_markovNumber) →
      (type_of% @LeanFrontier.MarkovTree.exists_sq_modEq_neg_one_markovNumber) :=
  fun h => (bridge 0).mp h

theorem to_left :
    (type_of% @LeanFrontier.MarkovTree.exists_sq_modEq_neg_one_markovNumber) →
      (type_of% @LeanFrontier.MarkovTree.isSquare_neg_one_mod_markovNumber) :=
  fun _ => @LeanFrontier.MarkovTree.isSquare_neg_one_mod_markovNumber

end Consilean
