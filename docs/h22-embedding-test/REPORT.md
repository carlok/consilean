# Can an embedding model find the replacement of a deprecated Mathlib theorem clearly better than word search?

Test H22 for consilean, 2 January 2027. The rules are in `AMENDMENT.md`, written before any model ran.

## Executive summary

**No, by the rule set before the test.** On the blind set, word search finds the right replacement among its first 10 answers for 78 of 112 pairs (69.6%). The chosen arm, the 4B model joined with word search, finds 86 (76.8%). The difference is 7.1 points, with a 95% interval from 1.8 to 12.5. The rule asked for at least 15 points.

- **Something useful?** A little. The gain is probably real, because the interval is above zero, but it is about half of what was asked. 7 of the 9 pairs won had been at rank 11 to 16 in word search, so just outside the first 10.
- **Best number in the table:** the small model with fine-tuning (B), 90 of 112 (80.4%). It was not the arm chosen on the development set, so it is an observation and not a result. It is also below 15 points.
- **A post?** Not on a forum. A short blog post is possible only as an honest "no": word search is hard to beat here.
- **Another library?** Not now. Tau Ceti is smaller than Mathlib, so it probably has fewer such pairs, and a gain of this size does not justify the work. Searching Tau Ceti for theorems that Mathlib already has made sense only after a clear yes.
- **Recommendation:** use word search.

If somebody wants to test B properly, it needs new pairs: Mathlib deprecations dated after 11 December 2026. This blind set covers 12 weeks and gave 112 usable pairs, so a similar one would be ready in spring. The bar would have to be fixed again before looking.

## Blind set: Mathlib v4.37.1, 137 pairs, 112 evaluated

| | first 1 | first 5 | first 10 | first 50 | difference at 10, points | 95% interval | only this one | only word search |
|---|---|---|---|---|---|---|---|---|
| word search | 43 (38.4%) | 72 (64.3%) | 78 (69.6%) | 95 (84.8%) |  |  |  |  |
| A: 0.6B model | 47 (42.0%) | 73 (65.2%) | 85 (75.9%) | 94 (83.9%) | +6.2 | +0.0 to +13.4 | 11 | 4 |
| A + word search | 48 (42.9%) | 82 (73.2%) | 86 (76.8%) | 99 (88.4%) | +7.1 | +2.7 to +12.5 | 8 | 0 |
| B: 0.6B fine-tuned | 58 (51.8%) | 85 (75.9%) | 90 (80.4%) | 99 (88.4%) | +10.7 | +4.5 to +17.0 | 13 | 1 |
| B + word search | 55 (49.1%) | 81 (72.3%) | 87 (77.7%) | 98 (87.5%) | +8.0 | +3.6 to +13.4 | 9 | 0 |
| C: 4B model | 54 (48.2%) | 84 (75.0%) | 87 (77.7%) | 95 (84.8%) | +8.0 | +1.8 to +15.2 | 12 | 3 |
| **C + word search (chosen)** | 56 (50.0%) | 82 (73.2%) | 86 (76.8%) | 97 (86.6%) | +7.1 | +1.8 to +12.5 | 9 | 1 |

The last two columns count the pairs found in the first 10 by that arm and not by word search, and the other way round. Only the chosen arm counts for the verdict.

Ranks of the chosen arm against word search: better for 51 pairs, worse for 18, equal for 43.

## Development set: Mathlib v4.34.0, 189 pairs, 181 evaluated

| | first 1 | first 5 | first 10 | first 50 | difference at 10, points | 95% interval | only this one | only word search |
|---|---|---|---|---|---|---|---|---|
| word search | 41 (22.7%) | 75 (41.4%) | 93 (51.4%) | 125 (69.1%) |  |  |  |  |
| A: 0.6B model | 41 (22.7%) | 91 (50.3%) | 97 (53.6%) | 120 (66.3%) | +2.2 | -3.3 to +7.7 | 15 | 11 |
| A + word search | 41 (22.7%) | 82 (45.3%) | 96 (53.0%) | 131 (72.4%) | +1.7 | -2.8 to +6.1 | 10 | 7 |
| B: 0.6B fine-tuned | 54 (29.8%) | 94 (51.9%) | 109 (60.2%) | 122 (67.4%) | +8.8 | +3.9 to +13.8 | 20 | 4 |
| B + word search | 47 (26.0%) | 94 (51.9%) | 103 (56.9%) | 135 (74.6%) | +5.5 | +1.7 to +9.9 | 12 | 2 |
| C: 4B model | 52 (28.7%) | 93 (51.4%) | 108 (59.7%) | 137 (75.7%) | +8.3 | +2.8 to +13.8 | 21 | 6 |
| **C + word search (chosen)** | 49 (27.1%) | 88 (48.6%) | 111 (61.3%) | 136 (75.1%) | +9.9 | +6.1 to +14.4 | 18 | 0 |

The arm was chosen here, by the third column, and written to `CHOICE.json` 54 seconds before the blind set was scored.

Word search does much better on the blind set than on the development set (69.6% against 51.4%), so the newer deprecations are easier for it.

## Checks

- Word search gave the numbers of the plan (41/75/93/125/135) on both machines.
- An independent script (`scripts/check_scores.py`) computed every rank again on the processor: word search with the plan's own code, the models from the stored vectors. On the blind set all ranks are identical. On the development set the counts in the first 10 are identical, and 13 ranks differ by less than 0.1%, because of rounding between card and processor.
- Texts cut at 512 tokens: 174 of 217,933 statements (0.08%), no query.
- Fine-tuning: loss on held-out pairs 0.510 before, 0.107 at half, 0.096 at the end, so no sign of overfitting.

## What departed from the plan

- The blind set has 137 pairs and not about 180; 112 could be evaluated, above the minimum of 80.
- The first machine's graphics driver hung at about 9:57 and the machine was deleted. One `nvidia-smi` call of this test was stuck in the driver; whether the repeated calls caused the hang is not known. The run continued on another card (RTX 3090 Ti in place of RTX 3080 Ti), from the saved fine-tuning state at step 288 of 576. The 0.6B vectors were made again. See the dated note in `AMENDMENT.md`.
- The short trial of stage 2 was done on the first card only.
- There are 9 wins and 1 loss to show, not 10 and 10. All are below, with 9 more pairs where the chosen arm ranks the replacement lower.
- Stage 6 (the two Lean repositories) did not run, because it was only for a success.

Remarks, all inside the rules: 8 of the 18,491 training pairs have a text equal to a statement of the test sets (the plan removes by key, not by text). In 2 of the 112 blind pairs the old and the new theorem have the same key, so no method can find them; they count as not found for everybody. The reader gives the same key to some theorems with equal short names, so 3 of the 112 pairs repeat another one; counted once each, the numbers are 78 and 85 of 109, a difference of 6.4 points, and the verdict is the same.

Card time: about 1.4 hours, trials included.

## Wins: found in the first 10 by the chosen arm, not by word search

- `Mathlib.Data.Set.Insert.set_compr_eq_eq_singleton` → `Mathlib.Data.Set.Insert.ofPred_eq_eq_singleton`
  word search: 488, chosen arm: 3
  - old: `{a : α} : { b | b = a } = {a}`
  - new: `{a : α} : { n | n = a } = {a}`
- `Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly.minpoly_toLin` → `Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly.minpoly_mulVecLin`
  word search: 41, chosen arm: 4
  - old: `(b : Basis n R N) (M : Matrix n n R) : minpoly R (toLin b b M) = minpoly R M`
  - new: `: minpoly R M.mulVecLin = minpoly R M`
- `Mathlib.Topology.ContinuousMap.Algebra.coeFnLinearMap_apply` → `Mathlib.Algebra.Module.FunLike.coeLinearMap_apply`
  word search: 16, chosen arm: 5
  - old: `(f : C(α, M)) (a : α) : coeFnLinearMap R f a = f a`
  - new: `(f : F) : coeLinearMap R F f = f`
- `Mathlib.Topology.Algebra.Module.Equiv.Basic.equivOfInverse` → `Mathlib.Topology.Algebra.Module.Equiv.Basic.ofContinuousLinearMap`
  word search: 12, chosen arm: 4
  - old: `(f₁ : M₁ →SL[σ₁₂] M₂) (f₂ : M₂ →SL[σ₂₁] M₁) (h₁ : Function.LeftInverse f₂ f₁) (h₂ : Function.RightInverse f₂ f₁) : M₁ ≃SL[σ₁₂] M₂`
  - new: `(h₁ : f₁ ∘SL f₂ = .id R₂ M₂) (h₂ : f₂ ∘SL f₁ = .id R₁ M₁) : M₁ ≃SL[σ₁₂] M₂`
- `Mathlib.Topology.Algebra.Module.Equiv.Basic.equivOfInverse` → `Mathlib.Topology.Algebra.Module.Equiv.Basic.ofContinuousLinearMap`
  word search: 12, chosen arm: 4
  - old: `(f₁ : M₁ →SL[σ₁₂] M₂) (f₂ : M₂ →SL[σ₂₁] M₁) (h₁ : Function.LeftInverse f₂ f₁) (h₂ : Function.RightInverse f₂ f₁) : M₁ ≃SL[σ₁₂] M₂`
  - new: `(h₁ : f₁ ∘SL f₂ = .id R₂ M₂) (h₂ : f₂ ∘SL f₁ = .id R₁ M₁) : M₁ ≃SL[σ₁₂] M₂`
- `Mathlib.Analysis.Polynomial.SignRight.signRight_ne_zero` → `Mathlib.Analysis.Polynomial.SignRight.signRight_eq_zero_iff`
  word search: 11, chosen arm: 4
  - old: `{x : R} {p : R[X]} (hp : p ≠ 0) : signRight x p ≠ 0`
  - new: `{x : R} {p : R[X]} : signRight x p = 0 ↔ p = 0`
- `Mathlib.MeasureTheory.Measure.ProbabilityMeasure.coeFn_comp_toFiniteMeasure_eq_coeFn` → `Mathlib.MeasureTheory.Measure.ProbabilityMeasure.coeFn_toFiniteMeasure`
  word search: 13, chosen arm: 6
  - old: `(ν : ProbabilityMeasure Ω) : (ν.toFiniteMeasure : Set Ω → ℝ≥0) = (ν : Set Ω → ℝ≥0)`
  - new: `(μ : ProbabilityMeasure Ω) : ⇑μ.toFiniteMeasure = μ`
- `Mathlib.Analysis.LocallyConvex.WeakDual.rightDualEquiv` → `Mathlib.Topology.Algebra.Module.IsCompatibleDual.equiv`
  word search: 13, chosen arm: 7
  - old: `(hr : B.SeparatingRight) : F ≃ₗ[𝕜] StrongDual 𝕜 (WeakBilin B)`
  - new: `(h : Function.Injective B.flip) : F ≃ₗ[𝕜] StrongDual 𝕜 E`
- `Mathlib.Topology.Algebra.Order.Polynomial.tendsto_nhds_iff` → `Mathlib.Topology.Algebra.Order.Polynomial.tendsto_atTop_nhds_iff`
  word search: 11, chosen arm: 7
  - old: `[TopologicalSpace F] [OrderTopology F] {c : F} : Tendsto P.eval atTop (𝓝 c) ↔ P.leadingCoeff = c ∧ P.degree ≤ 0`
  - new: `[TopologicalSpace F] [OrderTopology F] {c : F} : Tendsto P.eval atTop (𝓝 c) ↔ P = C c`

## Losses: found in the first 10 by word search, not by the chosen arm

- `Mathlib.Topology.Algebra.Module.Spaces.WeakBilin.coeFn_continuous` → `Mathlib.Topology.Algebra.Module.IsWeak.coeFn_continuous`
  word search: 3, chosen arm: 13
  - old: `: Continuous (pairing B · ·)`
  - new: `: Continuous (B · ·)`

## Ranked lower by the chosen arm, without changing side of rank 10

- `Mathlib.Analysis.SpecialFunctions.Complex.Arg.arg_mul_real` → `Mathlib.Analysis.SpecialFunctions.Complex.Arg.arg_mul_ofReal`
  word search: 1, chosen arm: 3
  - old: `{r : ℝ} (hr : 0 < r) (x : ℂ) : arg (x * r) = arg x`
  - new: `(x : ℂ) {r : ℝ} (hr : 0 < r) : arg (x * r) = arg x`
- `Mathlib.Topology.Algebra.Module.Equiv.Basic.toContinuousLinearMap_equivOfInverse` → `Mathlib.Topology.Algebra.Module.Equiv.Basic.toContinuousLinearMap_ofContinuousLinearMap`
  word search: 32, chosen arm: 83
  - old: `(f₁ : M₁ →SL[σ₁₂] M₂) (f₂ h₁ h₂) : (equivOfInverse f₁ f₂ h₁ h₂ : M₁ →SL[σ₁₂] M₂) = f₁`
  - new: `(h₁ h₂) : ofContinuousLinearMap f₁ f₂ h₁ h₂ = f₁`
- `Mathlib.Topology.Algebra.Module.Equiv.Basic.toContinuousLinearMap_equivOfInverse` → `Mathlib.Topology.Algebra.Module.Equiv.Basic.toContinuousLinearMap_ofContinuousLinearMap`
  word search: 32, chosen arm: 83
  - old: `(f₁ : M₁ →SL[σ₁₂] M₂) (f₂ h₁ h₂) : (equivOfInverse f₁ f₂ h₁ h₂ : M₁ →SL[σ₁₂] M₂) = f₁`
  - new: `(h₁ h₂) : ofContinuousLinearMap f₁ f₂ h₁ h₂ = f₁`
- `Mathlib.CategoryTheory.Limits.Presheaf.isColimitCoconeπOpCompShrinkYonedaObj` → `Mathlib.CategoryTheory.Functor.KanExtension.DenseAtCoyoneda.isColimitShrinkCoyonedaCoconeObj`
  word search: 2, chosen arm: 5
  - old: `(X : C) : IsColimit (coconeπOpCompShrinkYonedaObj F X)`
  - new: `(X : C) : IsColimit (((evaluation _ _).obj X).mapCocone (shrinkCoyonedaCocone.{w} P))`
- `Mathlib.Topology.Algebra.Module.Equiv.Basic.equivOfInverse_apply` → `Mathlib.Topology.Algebra.Module.Equiv.Basic.coe_ofContinuousLinearMap`
  word search: 37, chosen arm: 81
  - old: `(f₁ : M₁ →SL[σ₁₂] M₂) (f₂ h₁ h₂ x) : equivOfInverse f₁ f₂ h₁ h₂ x = f₁ x`
  - new: `(h₁ h₂) : ⇑(ofContinuousLinearMap f₁ f₂ h₁ h₂) = f₁`
- `Mathlib.Topology.Algebra.Module.Equiv.Basic.equivOfInverse` → `Mathlib.Topology.Algebra.Module.Equiv.Basic.coe_ofContinuousLinearMap`
  word search: 150, chosen arm: 306
  - old: `(f₁ : M₁ →SL[σ₁₂] M₂) (f₂ : M₂ →SL[σ₂₁] M₁) (h₁ : Function.LeftInverse f₂ f₁) (h₂ : Function.RightInverse f₂ f₁) : M₁ ≃SL[σ₁₂] M₂`
  - new: `(h₁ h₂) : ⇑(ofContinuousLinearMap f₁ f₂ h₁ h₂) = f₁`
- `Mathlib.Algebra.Divisibility.Basic.rightDvd_iff_op_dvd_op` → `Mathlib.Algebra.Divisibility.Basic.op_dvd_op_iff`
  word search: 1, chosen arm: 2
  - old: `: a ∣ᵣ b ↔ MulOpposite.op a ∣ MulOpposite.op b`
  - new: `: op a ∣ op b ↔ a ∣ᵣ b`
- `Mathlib.Algebra.Divisibility.Hom.map_dvd_iff_dvd_symm` → `Mathlib.Algebra.Divisibility.Hom.dvd_map_symm`
  word search: 1, chosen arm: 2
  - old: `(e : E) {b : N} : e a ∣ b ↔ a ∣ (MulEquivClass.toMulEquiv e).symm b`
  - new: `(e : M ≃* N) {b : N} : a ∣ e.symm b ↔ e a ∣ b`
- `Mathlib.Data.Multiset.Defs.quot_mk_to_coe` → `Mathlib.Data.Multiset.Defs.quot_mk_to_coe'`
  word search: 1, chosen arm: 2
  - old: `(l : List α) : @Eq (Multiset α) ⟦l⟧ l`
  - new: `(l : List α) : @Eq (Multiset α) (Quot.mk (· ≈ ·) l) l`
