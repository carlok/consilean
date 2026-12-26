# Sprint 21: the first pilot

60 random seeds of level 1 that passed every filter, in random order, with the grade that Claude gave each. The grades are explained in [`sprint-21.md`](../sprint-21.md). Letters are types, and `x1`, `x2` and so on are objects.

Grade 0: 22. Grade 1: 37. Grade 2: 1. Grade 3: 0. At least 1: 38, and 45 were asked.

**1.** Grade 0: a number structure that depends on an unused argument.

```
(A : Type u_1) (B : Type u_2) (C : Type u_3) [One A] [One B] [FunLike C A B] [OneHomClass C A B] [NatCast C] (x1 : ℕ) [A → NatCast B] [IsNatCastApply C]
  ⊢ ↑x1 = 1
```

**2.** Grade 1.

```
(A : Type u_1) [Preorder A] (x1 : MaxTropical A) (x2 : MaxTropical A) (x3 : A) (h1 : MaxTropical.untrop x1 ≤ x3) (h2 : x3 < MaxTropical.untrop x2)
  ⊢ x1 < x2
```

**3.** Grade 1.

```
(A : Type u_1) [NontriviallyNormedField A] (B : Type u_2) [NormedAddCommGroup B] [NormedSpace A B] (C : Type u_3) [TopologicalSpace C] (x1 : ModelWithCorners A B C) (x2 : Set B) [IsClosed x2]
  ⊢ IsClosed (↑x1 ⁻¹' x2)
```

**4.** Grade 0: 1 written as a leading coefficient.

```
(x1 : ℕ) (A : Type u_1) (x2 : MonomialOrder A) (x3 : A) [NeZero x1]
  ⊢ (x1 + x2.leadingCoeff (MvPolynomial.X x3)).AtLeastTwo
```

**5.** Grade 1.

```
(A : Type u_1) (B : Type u_2) [MeasurableSpace A] [MeasurableSpace B] [InvolutiveNeg B] (x1 : A → B) [MeasurableNeg B] (x2 : A → B) [MeasurableSingletonClass A] (h1 : Measurable x2) (h2 : {x | x2 x ≠ -x1 x}.Countable)
  ⊢ Measurable x1
```

**6.** Grade 1.

```
(A : Type u_1) [SeminormedAddCommGroup A]
  ⊢ IsTopologicalAddGroup A
```

**7.** Grade 1.

```
(A : Type u_1) [MonoidWithZero A] (x1 : Aˣ)
  ⊢ ↑x1 ∈ nonZeroDivisors A
```

**8.** Grade 1.

```
(x1 : Set ℝ) (h1 : MeasurableSet x1)
  ⊢ MeasurableSet (Real.cos ⁻¹' x1)
```

**9.** Grade 0: the hypothesis already says that the sets are equal.

```
(A : Type u_1) [TopologicalSpace A] (x1 : Set A) (x2 : Set A) (h1 : ∀ (x : A), x1 =ᶠ[nhds x] x2)
  ⊢ interior x1 = interior x2
```

**10.** Grade 0: 0 written as a Bernoulli value.

```
(x1 : ℕ) (x2 : ℕ)
  ⊢ bernoulliFun x1 (bernoulliFun (2 * x2 + 1) 2⁻¹) = ↑(bernoulli x1)
```

**11.** Grade 1.

```
(A : Type u_1) [TopologicalSpace A] [Mul A] [SeparatelyContinuousMul A] (x1 : A) (x2 : Set (Set A)) (h1 : TopologicalSpace.IsTopologicalBasis x2) (x3 : Set A) (h2 : x3 ∈ x2)
  ⊢ IsOpen ((fun x => x1 * x) ⁻¹' x3)
```

**12.** Grade 0: about an auxiliary object of one proof.

```
(A : Type u_1) [CategoryTheory.SmallCategory A] (B : Type u_2) (x1 : Cardinal.{u_1}) (x2 : CategoryTheory.IsCardinalFiltered.exists_cardinal_directed.Diagram A x1) [_root_.Fact x1.IsRegular] (h1 : HasCardinalLT B x1)
  ⊢ HasCardinalLT (↑(⋃ i, x2.W.toSet)) x1
```

**13.** Grade 0: "not exactly one of the two" for a definition.

```
(A : Type u_1) (B : Type u_2) (C : Type u_3) [Norm B] [Norm C] (x1 : ℝ) (x2 : Filter A) (x3 : A → B) (x4 : A → C)
  ⊢ Xor (Asymptotics.IsBigOWith x1 x2 x3 x4) ¬∀ᶠ (x : A) in x2, ‖x3 x‖ ≤ x1 * ‖x4 x‖
```

**14.** Grade 1.

```
(A : Type u_1) [SeminormedGroup A] [IsUltrametricDist A] (x1 : A) (x2 : A) (h1 : ‖x1 * x2‖ < max ‖x1‖ ‖x2‖)
  ⊢ ‖x1‖ ≤ ‖x2‖
```

**15.** Grade 1.

```
(A : Type u_1) [MeasurableSpace A] (x1 : ℕ → Set A) (h1 : ∀ (n : ℕ), MeasurableSet (x1 n)) (x2 : ℕ) [Countable A] (x3 : A → Set A) (h2 : Measurable x3)
  ⊢ Measurable fun a => memPartitionSet x1 x2 a ⊆ x3 a
```

**16.** Grade 1.

```
(A : Type u_1) [CommSemiring A] (x1 : A) (x2 : A) (x3 : A) (h1 : x2 + x3 = 0)
  ⊢ x1 + x2 + x3 = x1
```

**17.** Grade 1.

```
(A : Type u_1) [AddGroup A] (x1 : A)
  ⊢ x1 ∈ AddSubgroup.centralizer {0}
```

**18.** Grade 0: both sides wrapped in `op`.

```
(A : Type u_1) [Group A] (x1 : Subgroup A) (x2 : Subgroup A) [x1.Normal] [x2.Normal]
  ⊢ AddOpposite.op ⁅x1, x2⁆ ≤ AddOpposite.op (x1 ⊓ x2)
```

**19.** Grade 1.

```
(A : Type u_1) (B : Type u_2) [TopologicalSpace A] [Preorder B] (x1 : A → B) (x2 : A) (h1 : IsMaxOn x1 Set.univ x2)
  ⊢ IsLocalMax x1 x2
```

**20.** Grade 1.

```
(A : Type u_1) (B : Type u_2) [Fintype A] [CommMonoid B] [Preorder B] [MulLeftMono B]
  ⊢ Monotone (WithBot.map fun f => ∏ i, f i)
```

**21.** Grade 0: two names for one point.

```
(A : Type u_1) [TopologicalSpace A] (x1 : A) (x2 : A) (x3 : Set A) (h1 : IsGenericPoint x1 x3) (h2 : x1 = x2)
  ⊢ x2 ∈ x3
```

**22.** Grade 1.

```
(A : Type u_1) [NormedAddCommGroup A] [NormedSpace ℂ A] (x1 : WeakFEPair A) (h1 : IsStrongFEPair x1)
  ⊢ Continuous x1.Λ
```

**23.** Grade 1.

```
(A : Type u_1) (B : Type u_2) (x1 : Equiv.Perm B) (x2 : A → Prop) [DecidablePred x2] (x3 : B ≃ Subtype x2) (h1 : x1.IsCycle)
  ⊢ ∃ s, s.Nontrivial ∧ (x1.extendDomain x3).IsCycleOn s ∧ ∀ ⦃x : A⦄, ¬Function.IsFixedPt (⇑(x1.extendDomain x3)) x → x ∈ s
```

**24.** Grade 1.

```
(A : Type u_1) (B : Type u_2) [Nonempty A] [MeasurableSpace A] [MeasurableSpace B] (x1 : MeasureTheory.Measure B) [ProbabilityTheory.IsFiniteKernel (ProbabilityTheory.Kernel.const A x1)]
  ⊢ MeasureTheory.SFinite x1
```

**25.** Grade 0: the hypothesis never holds.

```
(x1 : Ideal ℝ) (h1 : IsAdic x1)
  ⊢ IsPrecomplete x1 ℝ
```

**26.** Grade 1.

```
(A : Type u_1) [CommMonoidWithZero A] [GCDMonoid A] (x1 : A) (x2 : A) (x3 : A) (h1 : IsUnit x3)
  ⊢ x1 ∣ x3 * lcm x2 x1
```

**27.** Grade 1.

```
(A : Type u_1) (B : Type u_1) [Fintype B] [DecidableEq A] (x1 : B → A) (h1 : Function.Bijective x1)
  ⊢ CategoryTheory.IsIso (TypeCat.ofHom (Fintype.bijInv h1))
```

**28.** Grade 1.

```
(A : Type u_1) [LE A] [WellQuasiOrderedLE A] [IsPreorder A fun x1 x2 => x1 ≤ x2] (x1 : ℕ → A)
  ⊢ ∃ g, ∀ (m n : ℕ), m ≤ n → x1 (g m) ≤ x1 (g n)
```

**29.** Grade 1.

```
(A : Type u_1) (B : Type u_2) [PseudoEMetricSpace A] [PseudoEMetricSpace B] [IsEmpty A] (x1 : NNReal) (x2 : NNReal) (x3 : A → B) (x4 : Set A)
  ⊢ HolderOnWith x1 x2 x3 x4
```

**30.** Grade 1.

```
(x1 : Ordinal.{u_1}) (x2 : Ordinal.{u_1}) (x3 : Ordinal.{u_1}) (x4 : Ordinal.{u_1} → Ordinal.{u_1} → Ordinal.{u_1}) (h1 : 1 < x2) (h2 : Ordinal.log x2 x1 < x3) (h3 : Ordinal.IsPrincipal x4 (x2 ^ x3)) (x5 : ℕ)
  ⊢ (x4 x1)^[x5] x1 < x2 ^ x3
```

**31.** Grade 0: 2 written as the order of a swap.

```
(x1 : ℕ) (A : Type u_1) (x2 : Equiv.Perm A) [DecidableEq A] [Finite A] (h1 : x2.IsSwap)
  ⊢ x1.div2 = x1 / orderOf x2
```

**32.** Grade 1.

```
(A : Type u_1) [Monoid A] [Finite A] (x1 : A) [Zero A] [IsRightCancelMulZero A] (h1 : x1 ≠ 0)
  ⊢ IsUnit x1
```

**33.** Grade 1.

```
(x1 : ℕ → ℕ → ℕ) (h1 : Primrec fun v => x1 v.head v.tail.head)
  ⊢ Primrec₂ x1
```

**34.** Grade 0: take the top element.

```
(A : Type u_1) [LE A] [OrderTop A] (x1 : Filter A)
  ⊢ ∃ s ∈ x1.sets, ∃ b, s ⊆ {x | x ≤ b}
```

**35.** Grade 0: the hypothesis always holds.

```
(A : Type u_1) [SeminormedAddCommGroup A] [InnerProductSpace ℝ A] (x1 : A) (x2 : A) (h1 : Commute ‖x1‖ ‖x2‖)
  ⊢ |inner ℝ x1 x2| ≤ ‖x2‖ * ‖x1‖
```

**36.** Grade 1.

```
(A : Type u_1) [AddGroup A] [DecidableEq A] (x1 : ℕ) (x2 : Finset A) (h1 : x1 < x2.card)
  ⊢ x1 < (x2 - x2).card
```

**37.** Grade 1.

```
(A : Type u_1) (B : Type u_2) [MeasurableSpace A] [Add A] [MeasurableAdd A] [MeasurableSpace B] (x1 : B → A) (x2 : A) (x3 : MeasureTheory.Measure B) (C : Type u_3) [MeasurableSpace C] (x4 : C → B) (x5 : MeasureTheory.Measure C) (h1 : MeasureTheory.MeasurePreserving x4 x5 x3) (h2 : MeasurableEmbedding x4) (h3 : AEMeasurable x1 x3)
  ⊢ AEMeasurable ((fun x => x1 x + x2) ∘ x4) x5
```

**38.** Grade 1.

```
(A : Type u_1) (B : Type u_2) (C : Type u_3) (x1 : B → C) (x2 : A → B) (x3 : Filter A) [PseudoMetricSpace C] (x4 : Set C) (h1 : IsCompact x4) (h2 : x4.Nonempty) (x5 : Filter B) (h3 : Filter.Tendsto x1 x5 (nhdsSet x4)) (h4 : Filter.Tendsto x2 x3 x5) (x6 : ℝ) (h5 : x6 > 0)
  ⊢ ∀ᶠ (x : A) in x3, Metric.infDist ((x1 ∘ x2) x) x4 < x6
```

**39.** Grade 0: associated natural numbers are equal.

```
(x1 : ℕ) (x2 : ℕ) (x3 : ℕ) (x4 : ℕ) (h1 : Associated x4 x1) [_root_.Fact (Nat.Prime x1)] (h2 : x3 ≠ 0)
  ⊢ x1 ^ x2 ∣ x3 ↔ x2 ≤ multiplicity x4 x3
```

**40.** Grade 1.

```
(A : Type u_1) [NormedAddCommGroup A] [Lattice A] [HasSolidNorm A] [IsOrderedAddMonoid A]
  ⊢ OrderClosedTopology A
```

**41.** Grade 0: a neighbourhood within everything.

```
(A : Type u_1) [TopologicalSpace A] (B : Type u_2) [Max A] [ContinuousSup A] (x1 : B → A) (x2 : B → A) (x3 : Filter B) (x4 : A) (x5 : A) (h1 : Filter.Tendsto x1 x3 (nhds x4)) (h2 : Filter.Tendsto x2 x3 (nhds x5))
  ⊢ Filter.Tendsto (x1 ⊔ x2) x3 (nhdsWithin (x4 ⊔ x5) Set.univ)
```

**42.** Grade 1.

```
(A : Type u_1) [Preorder A] (B : Type u_2) (x1 : B → A) [DecidableLE A] (x2 : List B) (h1 : x2 ≠ []) (x3 : A) [Std.IsLinearPreorder A] (x4 : A) (h2 : x1 (List.minOn x1 x2 h1) ≤ x4) (h3 : x4 ≤ x3)
  ⊢ ∃ x ∈ x2, x1 x ≤ x3
```

**43.** Grade 0: the definition, with = for "if and only if".

```
(A : Type u_1) (x1 : A → Prop) (x2 : A) (B : Type u_2) (x3 : Set B) [TopologicalSpace A] [TopologicalSpace B] (x4 : OpenPartialHomeomorph A B) (h1 : x4.IsImage {y | x1 y} x3) (h2 : x2 ∈ x4.source)
  ⊢ (↑x4 x2 ∈ x3) = x1 x2
```

**44.** Grade 0: the first hypothesis always holds.

```
(x1 : NNReal → Prop) (h1 : ∀ ⦃y x : NNReal⦄, x1 y → x1 x → (↑y ≤ ↑x ↔ y ≤ x)) [{x | Maximal x1 x}.OrdConnected]
  ⊢ {x | Maximal (fun x => ∃ x₀, x1 x₀ ∧ ↑x₀ = x) x}.OrdConnected
```

**45.** Grade 0: both sides negated.

```
(A : Type u_1) (B : Type u_2) [AddCommMonoid A] [TopologicalSpace A] (x1 : B → A) (x2 : A) (x3 : SummationFilter B) [T2Space A] [x3.NeBot] (h1 : Summable x1 x3)
  ⊢ ¬HasSum x1 x2 x3 ↔ ¬∑'[x3] (b : B), x1 b = x2
```

**46.** Grade 1.

```
(A : Type u_1) [DecidableEq A] [Nonempty A] (B : Type u_2) [SupSet B] (x1 : ℕ → B)
  ⊢ ⨆ x, x1 x.norm = ⨆ y, x1 y
```

**47.** Grade 1.

```
(x1 : Set ℕ) (h1 : x1.Finite)
  ⊢ Cardinal.mk ↑({p | Nat.Prime p} \ x1) = Cardinal.mk ↑{p | Nat.Prime p}
```

**48.** Grade 1.

```
(A : Type u_1) [AddMonoid A] (x1 : Set A) (x2 : Set A) (x3 : A) (h1 : IsAddUnit x3)
  ⊢ (fun x => x + x3) '' x1 = (fun x => x + x3) '' x2 ↔ x1 = x2
```

**49.** Grade 1.

```
(A : Type u_1) (B : Type u_2) [Denumerable A] [Primcodable B] (x1 : A → Prop) [DecidablePred x1] (x2 : A → B) (x3 : A → B) (h1 : PrimrecPred x1) (h2 : Primrec x2) (h3 : Primrec x3)
  ⊢ Nat.Primrec fun n =>
  Encodable.encode (if x1 (Denumerable.ofNat A n) then x2 (Denumerable.ofNat A n) else x3 (Denumerable.ofNat A n))
```

**50.** Grade 1.

```
(A : Type u_1) [Group A] (x1 : A) (x2 : A) (h1 : IsMulCentral x1)
  ⊢ ⁅x1, x2⁆ = 1
```

**51.** Grade 0: a bound made weaker with `min`.

```
(A : Type u_1) [DecidableEq A] [Add A] (x1 : ℕ) (x2 : Finset A) (x3 : Finset A) (x4 : Finset A) (h1 : x2 ⊆ x4)
  ⊢ min x1 (x2.addEnergy x3) ≤ x4.addEnergy x3
```

**52.** Grade 0: "not a member" through a named proposition.

```
(A : Type u_1) (B : A → Type u_2) (x1 : A → A → Ordering) [Std.TransCmp x1] (x2 : Std.ExtDTreeMap A B x1) (x3 : A) (x4 : Prop) (h1 : x3 ∈ x2 → x4) (h2 : ¬x4)
  ⊢ List.find? (fun x => x1 x.fst x3 == Ordering.eq) x2.toList = none
```

**53.** Grade 1.

```
(A : Type u_1) (B : Type u_2) (C : Type u_3) [Fintype A] [Fintype B] [CommMonoid C] (x1 : B → C) (x2 : A ≃ B)
  ⊢ ∏ i, x1 i = ∏ i, x1 (x2 i)
```

**54.** Grade 1.

```
(A : Type u_1) (B : Type u_2) (C : Type u_3) [Preorder B] [Preorder C] (x1 : B → C) (x2 : C) (x3 : A → B) (x4 : Filter A) [x4.NeBot] (h1 : Monotone x1) (h2 : Filter.Tendsto x3 x4 Filter.atBot) (h3 : IsGLB (Set.range x1) x2)
  ⊢ lowerBounds (Set.range (x1 ∘ x3)) = Set.Iic x2
```

**55.** Grade 0: the hypothesis can always be met.

```
(A : Type u_1) (B : A → Type u_2) [Finite A] [(i : A) → TopologicalSpace (B i)] (x1 : (i : A) → Set (Set (B i))) (h1 : ∀ (i : A), IsCountablySpanning (x1 i)) [∀ (i : A), SecondCountableTopology (B i)] [∀ (i : A), BorelSpace (B i)]
  ⊢ BorelSpace ((i : A) → B i)
```

**56.** Grade 2.

```
(A : Type u_1) [Group A] (x1 : ℕ → Subgroup A) (x2 : ℕ) (h1 : x1 x2 = ⊥) (h2 : Subgroup.IsDescendingCentralSeries x1) (x3 : ℕ)
  ⊢ x1 (x2 - x3) ≤ Subgroup.upperCentralSeries A x3
```

**57.** Grade 0: wrapped twice.

```
(A : Type u_1) [Finite A]
  ⊢ Nonempty (PLift (Fintype A))
```

**58.** Grade 1.

```
(A : Type u_1) [LE A] (x1 : Set A) [Std.Refl fun x1 x2 => x2 ≤ x1] (h1 : IsChain (fun x1 x2 => x2 ≤ x1) x1)
  ⊢ IsCodirectedOrder ↑x1
```

**59.** Grade 1.

```
(A : Type u_1) [PseudoMetricSpace A] (x1 : Set (A × A))
  ⊢ x1 ∈ uniformity A ↔ ∃ i, 0 < i ∧ {p | dist p.1 p.2 < i} ⊆ x1
```

**60.** Grade 0: a known parity, negated.

```
(A : Type u_1) (x1 : SimpleGraph A) [Finite A]
  ⊢ ¬Odd (Nat.card A) ↔ x1.oddComponents.ncard % 2 = 0
```
