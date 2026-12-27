# Sprint 22, level 1: the statements that were read

Two readers graded them in this order without knowing where they come from. Both are Claude: the first knew the plan, the second did not.
The grades are explained in [`sprint-22.md`](../sprint-22.md). Letters are types, and `x1`, `x2` and so on are objects.

| origin | read | 1 or more from both | 2 or more from both | 3 from both | 2 or more from only one |
|---|---:|---:|---:|---:|---:|
| the shortest | 40 | 15 | 1 | 0 | 3 |
| random, notions with 5 to 59 mentions | 40 | 24 | 4 | 0 | 1 |
| random, from everything that passed | 20 | 7 | 0 | 0 | 1 |
| Mathlib, with a description | 20 | 12 | 6 | 1 | 2 |

Of the 80 listed statements, 5 have grade 2 or more from both.

**1.** Grades 3 and 3. Mathlib, with a description.
First reader: Beatty sequences of conjugate irrational exponents: every positive integer lies in exactly one. A striking and complete statement.
Second reader: Beatty's theorem: for irrational r and conjugate s, the multiples' floors hit every positive integer exactly once between them. Surprising, complete and clean.
The theorem `Irrational.beattySeq_symmDiff_beattySeq_pos`.

```
(x1 : ℝ) (x2 : ℝ) (h1 : x1.HolderConjugate x2) (h2 : Irrational x1)
  ⊢ symmDiff {x : ℤ | ∃ k > 0, beattySeq x1 k = x} {x : ℤ | ∃ k > 0, beattySeq x2 k = x} = {n : ℤ | 0 < n}
```

**2.** Grades 0 and 1. Random, notions with 5 to 59 mentions.
First reader: A continuous function has a limit from the left. The value itself is the limit.
Second reader: A continuous function has a left limit at every point. Immediate, since the value is the limit, but usable where left limits are required.
From `IsCadlag.tendsto_nhdsLT` and `Continuous.isCadlag`. Gone: `IsCadlag`.

```
(A : Type u_1) (B : Type u_2) [TopologicalSpace A] [Preorder A] [TopologicalSpace B] (x1 : A → B) (h1 : Continuous x1) (x2 : A)
  ⊢ ∃ (l : B), Filter.Tendsto x1 (nhdsWithin x2 (Set.Iio x2)) (nhds l)
```

**3.** Grades 0 and 0. The shortest.
First reader: On an empty type every set is partially well ordered. Empty.
Second reader: On an empty type every set is partially well ordered. Nothing to check.
From `Set.partiallyWellOrderedOn_of_wellQuasiOrdered` and `wellQuasiOrdered_of_isEmpty`. Gone: `WellQuasiOrdered`.

```
(A : Type u_1) (x1 : A → A → Prop) [IsEmpty A] (x2 : Set A)
  ⊢ x2.PartiallyWellOrderedOn x1
```

**4.** Grades 0 and 0. The shortest.
First reader: The hypergraph with one edge is linear. Nothing to compare.
Second reader: The hypergraph with one edge is linear. With a single edge there are no pairs to compare, and non-emptiness is not needed.
From `Hypergraph.IsTrivial.isLinear` and `Hypergraph.IsTrivial.trivialOn`. Gone: `Hypergraph.IsTrivial`.

```
(A : Type u_1) (x1 : Set A) (h1 : x1.Nonempty)
  ⊢ (Hypergraph.trivialOn x1).IsLinear
```

**5.** Grades 2 and 2. Random, notions with 5 to 59 mentions.
First reader: The exponents in the Cantor normal form of an ordinal decrease strictly. Part of the classical theorem, clean.
Second reader: Exponents in the Cantor normal form of an ordinal strictly decrease. Basic structural property, part of the normal form theorem.
From `List.SortedGT.isChain` and `Ordinal.CNF.sortedGT`. Gone: `List.SortedGT`.

```
(x1 : Ordinal.{u_1}) (x2 : Ordinal.{u_1})
  ⊢ List.IsChain (fun (x1 x2 : Ordinal.{u_1}) => x1 > x2) (List.map Prod.fst (Ordinal.CNF x1 x2))
```

**6.** Grades 0 and 0. The shortest.
First reader: 1105 is not prime. One division.
Second reader: 1105 is not prime. A single arithmetic check, visible from the last digit.
From `Nat.IsCarmichael.not_prime` and `Nat.isCarmichael_1105`. Gone: `Nat.IsCarmichael`.

```

  ⊢ ¬Nat.Prime 1105
```

**7.** Grades 0 and 0. Random, from everything that passed.
First reader: Quasi-separated sets are the same after renaming the type. Only about notation.
Second reader: Quasi-separatedness is unchanged when the space is renamed by a type wrapper. Only about notation.
From `Topology.IsOpenEmbedding.isQuasiSeparated_iff` and `DomAddAct.isOpenEmbedding_mk`. Gone: `Topology.IsOpenEmbedding`.

```
(A : Type u_1) [TopologicalSpace A] (x1 : Set A)
  ⊢ IsQuasiSeparated x1 ↔ IsQuasiSeparated (⇑DomAddAct.mk '' x1)
```

**8.** Grades 1 and 1. Mathlib, with a description.
First reader: For a prime p, a p-th root of unity is primitive or 1. Useful, ordinary.
Second reader: For prime p, a p-th root of unity in a domain is 1 or primitive. Useful ordinary lemma.
The theorem `mem_nthRootsFinset_iff_of_prime`.

```
(A : Type u_4) [CommRing A] [IsDomain A] (x1 : ℕ) (h1 : Nat.Prime x1) (x2 : A)
  ⊢ x2 ∈ Polynomial.nthRootsFinset x1 1 ↔ IsPrimitiveRoot x2 x1 ∨ x2 = 1
```

**9.** Grades 0 and 0. The shortest.
First reader: The identity is a dense inducing map. Nothing.
Second reader: The identity map is a dense inducing map. Says nothing.
From `IsDenseEmbedding.isDenseInducing` and `IsDenseEmbedding.id`. Gone: `IsDenseEmbedding`.

```
(A : Type u_1) [TopologicalSpace A]
  ⊢ IsDenseInducing id
```

**10.** Grades 2 and 2. Random, notions with 5 to 59 mentions.
First reader: Matroid: if no single element of Y raises the rank of X, X and Y have the same closure. A numbered textbook lemma.
Second reader: In a matroid, if no single element of Y raises the finite rank of X, then X and Y have equal closure. Good local-to-global principle.
From `Matroid.IsRkFinite.closure_eq_closure_of_subset_of_forall_insert` and `Matroid.IsBasis'.isRkFinite_of_finite`. Gone: `Matroid.IsRkFinite`.

```
(A : Type u_1) (x1 : Matroid A) (x2 : Set A) (x3 : Set A) (x4 : Set A) (h1 : x1.IsBasis' x4 x2) (h2 : x4.Finite) (h3 : x2 ⊆ x3) (h4 : ∀ e ∈ x3 \ x2, x1.eRk (insert e x2) ≤ x1.eRk x2)
  ⊢ x1.closure x2 = x1.closure x3
```

**11.** Grades 1 and 1. Random, notions with 5 to 59 mentions.
First reader: A function constant on connected clopen sets of a locally connected space has closed fibres. Ordinary.
Second reader: In a locally connected space, a function constant on clopen connected sets has closed fibres. Reasonable helper; really the function is locally constant.
From `IsLocallyConstant.isClosed_fiber` and `IsLocallyConstant.of_constant_on_connected_clopens`. Gone: `IsLocallyConstant`.

```
(A : Type u_1) (B : Type u_2) [TopologicalSpace A] (x1 : A → B) [LocallyConnectedSpace A] (h1 : ∀ (U : Set A), IsConnected U → IsClopen U → ∀ x ∈ U, ∀ y ∈ U, x1 y = x1 x) (x2 : B)
  ⊢ IsClosed {x : A | x1 x = x2}
```

**12.** Grades 0 and 0. Mathlib, with a description.
First reader: A sub-object closed under scalars is closed under scalars. Definition.
Second reader: A set-like object closed under scalar multiplication is closed under scalar multiplication. The definition spelled out.
The theorem `SMulMemClass.smul_mem`.

```
(A : Type u_1) (x1 : outParam (Type u_2)) (B : Type u_3) (x2 : SMul x1 B) (x3 : SetLike A B) [SMulMemClass A x1 B] (x4 : A) (x5 : x1) (x6 : B) (h1 : x6 ∈ x4)
  ⊢ x5 • x6 ∈ x4
```

**13.** Grades 1 and 1. Random, notions with 5 to 59 mentions.
First reader: Closed under countable infima implies closed under binary infima. Easy lemma.
Second reader: A family closed under countable infima is closed under binary infima. Small useful step.
From `CountableInfClosed.infClosed` and `CountableInfClosed.of_iInf_mem`. Gone: `CountableInfClosed`.

```
(A : Type u_1) [CompleteLattice A] (x1 : Set A) (h1 : ∀ (A_1 : ℕ → A), (∀ (n : ℕ), A_1 n ∈ x1) → ⨅ (n : ℕ), A_1 n ∈ x1)
  ⊢ InfClosed x1
```

**14.** Grades 0 and 0. Random, notions with 5 to 59 mentions.
First reader: A minimum composed with an antitone map is a maximum, in filter spelling. Close to the definition.
Second reader: An antitone map turns a minimum along a filter into a maximum, with the maximum written out as a limit. Definition unfolded.
From `IsMaxFilter.tendsto_principal_Iic` and `IsMinFilter.comp_antitone`. Gone: `IsMaxFilter`.

```
(A : Type u_1) (B : Type u_2) (C : Type u_3) [Preorder B] [Preorder C] (x1 : B → C) (x2 : A → B) (x3 : Filter A) (x4 : A) (h1 : IsMinFilter x2 x3 x4) (h2 : Antitone x1)
  ⊢ Filter.Tendsto (x1 ∘ x2) x3 (Filter.principal (Set.Iic ((x1 ∘ x2) x4)))
```

**15.** Grades 2 and 3. Mathlib, with a description.
First reader: Euler's constant as minus the integral of log t times exp(-t). Classical closed formula, worth stating.
Second reader: Euler's constant equals minus the integral of log t times exp(-t) over the positive axis. Striking closed form for a constant defined by a limit.
The theorem `Real.eulerMascheroniConstant_eq_neg_integral_log`.

```

  ⊢ Real.eulerMascheroniConstant = -∫ (t : ℝ) in Set.Ioi 0, Real.log t * Real.exp (-t)
```

**16.** Grades 0 and 1. The shortest.
First reader: An internal property of the state of the extended gcd program. Only bookkeeping.
Second reader: The reduced state of the extended Euclidean algorithm keeps its determinant condition. Internal correctness lemma; definition judged by its name.
From `PNat.XgcdType.reduce_isSpecial'` and `PNat.XgcdType.start_isSpecial`. Gone: `PNat.XgcdType.IsSpecial`.

```
(x1 : ℕ+) (x2 : ℕ+)
  ⊢ (PNat.XgcdType.start x1 x2).reduce.IsSpecial'
```

**17.** Grades 2 and 2. The shortest.
First reader: The discriminant modular form vanishes at the cusp. Short standard fact with content.
Second reader: The modular discriminant vanishes at the cusp at infinity. Clean basic fact, the heart of its being a cusp form.
From `UpperHalfPlane.IsZeroAtImInfty.valueAtInfty_eq_zero` and `ModularForm.discriminant_isZeroAtImInfty`. Gone: `UpperHalfPlane.IsZeroAtImInfty`.

```

  ⊢ UpperHalfPlane.valueAtInfty ModularForm.discriminant = 0
```

**18.** Grades 0 and 0. The shortest.
First reader: An empty pre-set has the rank of the empty set. Nothing.
Second reader: A pre-set with no elements has the rank of the empty set. The empty set under another name.
From `PSet.rank_congr` and `PSet.equiv_empty`. Gone: `PSet.Equiv`.

```
(x1 : PSet.{u_1}) [IsEmpty x1.Type]
  ⊢ x1.rank = ∅.rank
```

**19.** Grades 0 and 0. Random, from everything that passed.
First reader: A cofinite set in an infinite type has natural cardinality 0. An artefact of the convention for infinite sets.
Second reader: A cofinite subset of an infinite type has natural-number cardinality zero. Only reflects the convention that infinite sets get value zero.
From `Set.Infinite.ncard` and `Set.infinite_of_finite_compl`. Gone: `Set.Infinite`.

```
(A : Type u_1) (x1 : Set A) [Infinite A] (h1 : x1ᶜ.Finite)
  ⊢ x1.ncard = 0
```

**20.** Grades 1 and 0. Random, from everything that passed.
First reader: A number equals n exactly if comparison with it is comparison of the ceiling with n. Ordinary lemma.
Second reader: A number equals n exactly when both have the same lower bounds, with one side rewritten by the ceiling rule. A disguise.
From `GaloisConnection.u_eq` and `Nat.gc_ceil_coe`. Gone: `GaloisConnection`.

```
(A : Type u_1) [Semiring A] [PartialOrder A] [FloorSemiring A] (x1 : A) (x2 : ℕ)
  ⊢ ↑x2 = x1 ↔ ∀ (x : A), x ≤ x1 ↔ ⌈x⌉₊ ≤ x2
```

**21.** Grades 1 and 1. Random, notions with 5 to 59 mentions.
First reader: A central order-cancellable element is regular. Ordinary.
Second reader: An element commuting with everything and cancellable for the order on the left can be cancelled on the right. Ordinary helper.
From `IsAddLeftRegular.right_of_addCommute` and `AddLECancellable.isAddLeftRegular`. Gone: `IsAddLeftRegular`.

```
(A : Type u_1) [Add A] [PartialOrder A] (x1 : A) (h1 : ∀ (b : A), AddCommute x1 b) (h2 : AddLECancellable x1)
  ⊢ IsAddRightRegular x1
```

**22.** Grades 0 and 0. The shortest.
First reader: On a one-point type every filter is countably generated. Nothing.
Second reader: On a type with at most one element every filter is countably generated. Degenerate case.
From `Filter.Subsingleton.isCountablyGenerated` and `Filter.Subsingleton.of_subsingleton`. Gone: `Filter.Subsingleton`.

```
(A : Type u_1) (x1 : Filter A) [Subsingleton A]
  ⊢ x1.IsCountablyGenerated
```

**23.** Grades 1 and 1. Random, notions with 5 to 59 mentions.
First reader: A minimum on a neighbourhood becomes a local maximum under an antitone map. Ordinary.
Second reader: A minimum on a neighbourhood becomes a local maximum after an antitone map. Ordinary lemma.
From `IsLocalMin.comp_antitone` and `IsMinOn.isLocalMin`. Gone: `IsLocalMin`.

```
(A : Type u_1) (B : Type u_2) [TopologicalSpace A] [Preorder B] (C : Type u_3) [Preorder C] (x1 : A → B) (x2 : A) (x3 : Set A) (h1 : IsMinOn x1 x3 x2) (h2 : x3 ∈ nhds x2) (x4 : B → C) (h3 : Antitone x4)
  ⊢ IsLocalMax (x4 ∘ x1) x2
```

**24.** Grades 1 and 1. Random, notions with 5 to 59 mentions.
First reader: Local maximum, sign change and antitone map together. Ordinary and somewhat contrived.
Second reader: If f has a local maximum and g is antitone, g of minus f has a local maximum. Two sign changes combined; routine helper.
From `IsLocalMin.comp_antitone` and `IsLocalMax.neg`. Gone: `IsLocalMin`.

```
(A : Type u_1) (B : Type u_2) [TopologicalSpace A] [AddCommGroup B] [PartialOrder B] [IsOrderedAddMonoid B] (C : Type u_3) [Preorder C] (x1 : A → B) (x2 : A) (h1 : IsLocalMax x1 x2) (x3 : B → C) (h2 : Antitone x3)
  ⊢ IsLocalMax (x3 ∘ fun (x : A) => -x1 x) x2
```

**25.** Grades 0 and 0. Random, from everything that passed.
First reader: Compact support survives a change of universe. Only bookkeeping.
Second reader: Compact support survives composition with the universe-lifting wrapper. Only about notation.
From `HasCompactMulSupport.comp_isClosedEmbedding` and `Topology.IsClosedEmbedding.uliftDown`. Gone: `Topology.IsClosedEmbedding`.

```
(A : Type u_1) [TopologicalSpace A] (B : Type u_2) [One B] (x1 : A → B) (h1 : HasCompactMulSupport x1)
  ⊢ HasCompactMulSupport (x1 ∘ ULift.down)
```

**26.** Grades 1 and 0. The shortest.
First reader: The scheme property attached to standard open immersions of rings is stable under base change. Ordinary, technical.
Second reader: Assumes standard open immersions form a local property of ring maps, which fails (k to k times k). The hypothesis never holds.
From `AlgebraicGeometry.HasRingHomProperty.isStableUnderBaseChange` and `RingHom.IsStandardOpenImmersion.isStableUnderBaseChange`. Gone: `RingHom.IsStableUnderBaseChange`.

```
(x1 : CategoryTheory.MorphismProperty AlgebraicGeometry.Scheme) [AlgebraicGeometry.HasRingHomProperty x1 @RingHom.IsStandardOpenImmersion]
  ⊢ x1.IsStableUnderBaseChange
```

**27.** Grades 1 and 1. Random, notions with 5 to 59 mentions.
First reader: Two disjoint finite sets with open union in a Hausdorff space: the second is open. Small exercise.
Second reader: In a Hausdorff space, if two disjoint finite sets have open union, each is open. Small lemma.
From `SeparatedNhds.isOpen_right_of_isOpen_union` and `SeparatedNhds.of_finite`. Gone: `SeparatedNhds`.

```
(A : Type u_1) [TopologicalSpace A] [T2Space A] (x1 : Set A) (x2 : Set A) (h1 : x1.Finite) (h2 : x2.Finite) (h3 : Disjoint x1 x2) (h4 : IsOpen (x1 ∪ x2))
  ⊢ IsOpen x2
```

**28.** Grades 1 and 2. The shortest.
First reader: The cardinal of a universe is a strong pre-limit. Correct and ordinary; the full statement is inaccessibility.
Second reader: The cardinal of a universe is a strong limit: power sets of smaller sets stay smaller. Half of its being inaccessible.
From `Cardinal.IsInaccessible.isStrongPrelimit` and `Cardinal.IsInaccessible.univ`. Gone: `Cardinal.IsInaccessible`.

```

  ⊢ Cardinal.univ.{u_1, u_2}.IsStrongPrelimit
```

**29.** Grades 0 and 0. Random, notions with 5 to 59 mentions.
First reader: If pure inseparability is a local property then it holds for localisations. One part of the hypothesis.
Second reader: Assumes pure inseparability is a local property, but localisation maps are not integral. Hypothesis never holds, and conclusion seems contained in it.
From `RingHom.PropertyIsLocal.HoldsForLocalizationAway` and `RingHom.IsPurelyInseparable.containsIdentities`. Gone: `RingHom.ContainsIdentities`.

```
(h1 : RingHom.PropertyIsLocal @RingHom.IsPurelyInseparable)
  ⊢ RingHom.HoldsForLocalizationAway @RingHom.IsPurelyInseparable
```

**30.** Grades 1 and 1. The shortest.
First reader: An algebra of sets is a semiring of sets. Ordinary remark.
Second reader: Every algebra of sets is a semiring of sets. Standard small implication between definitions.
From `MeasureTheory.IsSetRing.isSetSemiring` and `MeasureTheory.IsSetAlgebra.isSetRing`. Gone: `MeasureTheory.IsSetRing`.

```
(A : Type u_1) (x1 : Set (Set A)) (h1 : MeasureTheory.IsSetAlgebra x1)
  ⊢ MeasureTheory.IsSetSemiring x1
```

**31.** Grades 1 and 1. Random, notions with 5 to 59 mentions.
First reader: A unit can be cancelled from an inequality in a commutative ordered monoid. Ordinary.
Second reader: In a commutative ordered monoid, a unit can be cancelled from both sides of an inequality. Ordinary lemma.
From `MulLECancellable.mul_le_mul_iff_right` and `IsUnit.mulLECancellable`. Gone: `MulLECancellable`.

```
(A : Type u_1) [Monoid A] [LE A] [MulLeftMono A] (x1 : A) (x2 : A) (x3 : A) [IsMulCommutative A] (h1 : IsUnit x1)
  ⊢ x2 * x1 ≤ x3 * x1 ↔ x2 ≤ x3
```

**32.** Grades 1 and 1. Random, notions with 5 to 59 mentions.
First reader: Filters below a principal filter come back under a map with a right inverse on the set. Ordinary.
Second reader: If f undoes g on s, pushing the filters below s through g and then f gives them all back. Technical helper.
From `Set.LeftInvOn.image_image` and `Set.RightInvOn.filter_map_Iic`. Gone: `Set.LeftInvOn`.

```
(A : Type u_1) (B : Type u_2) (x1 : Set B) (x2 : B → A) (x3 : A → B) (h1 : Set.RightInvOn x2 x3 x1)
  ⊢ Filter.map x3 '' Filter.map x2 '' Set.Iic (Filter.principal x1) = Set.Iic (Filter.principal x1)
```

**33.** Grades 0 and 0. Random, notions with 5 to 59 mentions.
First reader: A function on a one-point type is constant. Nothing.
Second reader: A function on a type with at most one element is constant on any set. Degenerate.
From `Function.IsConst.isConstOn` and `Function.IsConst.of_subsingleton_domain`. Gone: `Function.IsConst`.

```
(A : Sort u_1) (B : Type u_2) (x1 : B → A) (x2 : Set B) [Subsingleton B]
  ⊢ Function.IsConstOn x1 x2
```

**34.** Grades 1 and 0. Random, from everything that passed.
First reader: If the numerator of 1/f is separable, so is the denominator of f. The two agree up to a unit.
Second reader: If 1/f has separable numerator, f has separable denominator. Same polynomial up to a constant; the assumption that f is nonzero is redundant.
From `Associated.separable` and `RatFunc.associated_num_inv`. Gone: `Associated`.

```
(A : Type u_1) [Field A] (x1 : RatFunc A) (h1 : x1 ≠ 0) (h2 : x1⁻¹.num.Separable)
  ⊢ x1.denom.Separable
```

**35.** Grades 2 and 2. Mathlib, with a description.
First reader: A nontrivial ring with the Orzech property satisfies the strong rank condition. A clean implication between two named ring properties.
Second reader: A nontrivial ring with the Orzech property satisfies the strong rank condition. Clean implication between two known module-theoretic conditions.
The theorem `strongRankCondition_of_orzechProperty`.

```
(A : Type u) [Semiring A] [Nontrivial A] [OrzechProperty A]
  ⊢ StrongRankCondition A
```

**36.** Grades 0 and 0. Mathlib, with a description.
First reader: Negation of a function is taken pointwise. Definition.
Second reader: Minus f evaluated at x is minus f(x). The definition of pointwise negation.
The theorem `neg_apply`.

```
(A : Type u_1) (x1 : outParam (Type u_2)) (x2 : outParam (x1 → Type u_3)) (x3 : DFunLike A x1 x2) (x4 : (a : x1) → Neg (x2 a)) (x5 : Neg A) [IsNegApply A] (x6 : A) (x7 : x1)
  ⊢ (-x6) x7 = -x6 x7
```

**37.** Grades 1 and 1. Random, from everything that passed.
First reader: Inner regularity of a measure passes to an open embedding. Ordinary, with technical packaging.
Second reader: Pulling back an inner regular measure along an open embedding, written as a partial homeomorphism, keeps inner regularity. Ordinary technical lemma.
From `MeasureTheory.Measure.InnerRegular.comap'` and `OpenPartialHomeomorph.isOpenEmbedding`. Gone: `Topology.IsOpenEmbedding`.

```
(A : Type u_1) (B : Type u_2) [TopologicalSpace A] [TopologicalSpace B] [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B] [BorelSpace B] (x1 : MeasureTheory.Measure B) [x1.InnerRegular] (x2 : OpenPartialHomeomorph A B) (h1 : x2.source = Set.univ)
  ⊢ (MeasureTheory.Measure.comap (↑x2) x1).InnerRegular
```

**38.** Grades 1 and 1. Random, from everything that passed.
First reader: Restriction of a measure and inversion can be exchanged. Ordinary.
Second reader: Restricting the inverted measure to a set is inverting the measure restricted to the inverted set. Bookkeeping lemma.
From `MeasurableEmbedding.restrict_map` and `measurableEmbedding_inv`. Gone: `MeasurableEmbedding`.

```
(A : Type u_1) [InvolutiveInv A] [MeasurableSpace A] [MeasurableInv A] (x1 : MeasureTheory.Measure A) (x2 : Set A)
  ⊢ (MeasureTheory.Measure.map Inv.inv x1).restrict x2 = MeasureTheory.Measure.map Inv.inv (x1.restrict (Inv.inv ⁻¹' x2))
```

**39.** Grades 0 and 0. The shortest.
First reader: 561 is not prime. One division.
Second reader: 561 is not prime. A single arithmetic check.
From `Nat.IsCarmichael.not_prime` and `Nat.isCarmichael_561`. Gone: `Nat.IsCarmichael`.

```

  ⊢ ¬Nat.Prime 561
```

**40.** Grades 0 and 1. The shortest.
First reader: The algebra generated by a family of sets is a ring of sets. Every algebra is.
Second reader: The algebra of sets generated by a family is a ring of sets. Immediate but usable.
From `MeasureTheory.IsSetAlgebra.isSetRing` and `MeasureTheory.isSetAlgebra_generateSetAlgebra`. Gone: `MeasureTheory.IsSetAlgebra`.

```
(A : Type u_1) (x1 : Set (Set A))
  ⊢ MeasureTheory.IsSetRing (MeasureTheory.generateSetAlgebra x1)
```

**41.** Grades 0 and 0. Random, notions with 5 to 59 mentions.
First reader: Part of an independent set of the dual matroid lies in the ground set. Holds by definition.
Second reader: A coindependent set lies in the ground set, so any intersection with it does too. The intersection adds nothing.
From `Matroid.Coindep.subset_ground` and `Matroid.Indep.inter_left`. Gone: `Matroid.Coindep`.

```
(A : Type u_1) (x1 : Matroid A) (x2 : Set A) (x3 : Set A) (h1 : x1✶.Indep x3)
  ⊢ x2 ∩ x3 ⊆ x1.E
```

**42.** Grades 0 and 0. Mathlib, with a description.
First reader: A right-continuous filtration contains its right-continuous version. Definition.
Second reader: The right-continuous version of a right-continuous filtration is contained in it. Definition spelled out.
The theorem `MeasureTheory.Filtration.IsRightContinuous.RC`.

```
(A : Type u_1) (B : Type u_2) (x1 : MeasurableSpace A) (x2 : PartialOrder B) (x3 : MeasureTheory.Filtration B x1) [x3.IsRightContinuous]
  ⊢ x3.rightCont ≤ x3
```

**43.** Grades 1 and 1. The shortest.
First reader: If n is finite then 2^n is finite, said of the first infinite cardinal. Ordinary.
Second reader: Two to a finite power is finite, stated as aleph-zero being a strong limit. Useful but only that.
From `Cardinal.IsStrongLimit.isStrongPrelimit` and `Cardinal.isStrongLimit_aleph0`. Gone: `Cardinal.IsStrongLimit`.

```

  ⊢ Cardinal.aleph0.IsStrongPrelimit
```

**44.** Grades 0 and 1. Mathlib, with a description.
First reader: A topology with continuous operations that is as fine as needed is the module topology. Definition spelled out.
Second reader: A criterion for a topology to be the module topology, by continuity of the identity. The display hides which topologies are compared.
The theorem `IsModuleTopology.of_continuous_id`.

```
(A : Type u_1) [TopologicalSpace A] (B : Type u_2) [Add B] [SMul A B] [TopologicalSpace B] [ContinuousAdd B] [ContinuousSMul A B] (h1 : Continuous id)
  ⊢ IsModuleTopology A B
```

**45.** Grades 2 and 2. Mathlib, with a description.
First reader: The category of groups has all limits of the sizes that fit. Standard proposition.
Second reader: The category of groups has all limits of suitable size. Clean completeness statement with universe conditions.
The theorem `GrpCat.hasLimitsOfSize`.

```
[UnivLE.{v, u}]
  ⊢ CategoryTheory.Limits.HasLimitsOfSize.{w, v, u, u + 1} GrpCat
```

**46.** Grades 1 and 0. Random, from everything that passed.
First reader: The signed variation of the identity between two points is at most its total variation on the interval. Ordinary, special.
Second reader: The variation of the identity between two points is at most its variation over the interval. A piece is no longer than the whole.
From `variationOnFromTo.abs_le_eVariationOn` and `BoundedVariationOn.id_Icc`. Gone: `BoundedVariationOn`.

```
(x1 : ℝ) (x2 : ℝ) (x3 : ℝ) (x4 : ℝ)
  ⊢ |variationOnFromTo id (Set.Icc x1 x2) x3 x4| ≤ (eVariationOn id (Set.Icc x1 x2)).toReal
```

**47.** Grades 0 and 0. Mathlib, with a description.
First reader: The identity is Scott continuous. Nothing.
Second reader: The identity is upper Scott continuous. Says nothing.
The theorem `UpperScottContinuous.fun_id`.

```
(A : Type u_1) [Preorder A]
  ⊢ UpperScottContinuous fun (x : A) => x
```

**48.** Grades 1 and 1. The shortest.
First reader: Finite presentation survives composition with a localisation at one element. Technical step.
Second reader: A finitely presented ring map followed by a localisation at one element is finitely presented. Ordinary step for local properties.
From `RingHom.PropertyIsLocal.StableUnderCompositionWithLocalizationAwayTarget` and `RingHom.finitePresentation_isLocal`. Gone: `RingHom.PropertyIsLocal`.

```

  ⊢ RingHom.StableUnderCompositionWithLocalizationAwayTarget @RingHom.FinitePresentation
```

**49.** Grades 1 and 0. Random, notions with 5 to 59 mentions.
First reader: Loops of a strict restriction are the loops inside the smaller ground set. Ordinary.
Second reader: Loops of a strict restriction are the loops of the matroid lying in its ground set. Strictness is not needed.
From `Matroid.IsRestriction.isLoop_iff` and `Matroid.IsStrictRestriction.isRestriction`. Gone: `Matroid.IsRestriction`.

```
(A : Type u_1) (x1 : Matroid A) (x2 : Matroid A) (x3 : A) (h1 : x2.IsStrictRestriction x1)
  ⊢ x2.IsLoop x3 ↔ x3 ∈ x2.E ∧ x1.IsLoop x3
```

**50.** Grades 2 and 3. Mathlib, with a description.
First reader: A set can be made a field exactly if its cardinal is a prime power, infinite ones included. Clean, complete answer.
Second reader: A set carries a field structure exactly when its cardinality is a prime power, infinite cardinals included. Complete, short and memorable classification.
The theorem `Field.nonempty_iff`.

```
(A : Type u)
  ⊢ Nonempty (Field A) ↔ IsPrimePow (Cardinal.mk A)
```

**51.** Grades 2 and 2. Mathlib, with a description.
First reader: A functor is a right adjoint if all its comma categories have initial objects. Textbook criterion.
Second reader: If every comma category under a functor has an initial object, the functor is a right adjoint. Core criterion behind adjoint functor theorems.
The theorem `CategoryTheory.isRightAdjointOfStructuredArrowInitials`.

```
(A : Type u₁) (B : Type u₂) [CategoryTheory.Category.{v₁, u₁} A] [CategoryTheory.Category.{v₂, u₂} B] (x1 : CategoryTheory.Functor B A) [∀ (A_1 : A), CategoryTheory.Limits.HasInitial (CategoryTheory.StructuredArrow A_1 x1)]
  ⊢ x1.IsRightAdjoint
```

**52.** Grades 1 and 1. Random, from everything that passed.
First reader: The inclusion of a subset attached to a normal function is normal. The subset is not visible; likely image or fixed points.
Second reader: From a normal function, inclusion of some associated subtype is normal. Display hides the subtype, probably the range or fixed points.
From a theorem that Sprint 16 keeps back and `Order.IsNormal.isClub_range`. Gone: `IsClub`.

```
(A : Type u_1) [LinearOrder A] [WellFoundedLT A] (x1 : A → A) (h1 : Order.IsNormal x1)
  ⊢ Order.IsNormal Subtype.val
```

**53.** Grades 1 and 1. The shortest.
First reader: Functions are told apart by points: the one-point type separates. Ordinary.
Second reader: Maps of sets are distinguished by points: the one-point set separates. Standard example, small content.
From `CategoryTheory.ObjectProperty.IsStrongGenerator.isSeparating` and `CategoryTheory.Types.isStrongGenerator_punit`. Gone: `CategoryTheory.ObjectProperty.IsStrongGenerator`.

```

  ⊢ (CategoryTheory.ObjectProperty.singleton PUnit.{u_1 + 1}).IsSeparating
```

**54.** Grades 0 and 0. Random, notions with 5 to 59 mentions.
First reader: A maximum becomes a maximum in the dual order after an antitone map. Only spelling.
Second reader: An antitone map turns a maximum into a minimum, written as a maximum in the reversed order. A disguise.
From `IsMinFilter.dual` and `IsMaxFilter.comp_antitone`. Gone: `IsMinFilter`.

```
(A : Type u_1) (B : Type u_2) (C : Type u_3) [Preorder B] [Preorder C] (x1 : B → C) (x2 : A → B) (x3 : Filter A) (x4 : A) (h1 : IsMaxFilter x2 x3 x4) (h2 : Antitone x1)
  ⊢ IsMaxFilter (⇑OrderDual.toDual ∘ x1 ∘ x2) x3 x4
```

**55.** Grades 1 and 1. The shortest.
First reader: The one-point type detects isomorphisms of types. Ordinary.
Second reader: The one-point set detects bijections among maps of sets. Standard example, small content.
From `CategoryTheory.IsSeparator.isDetector` and `CategoryTheory.Types.isSeparator_punit`. Gone: `CategoryTheory.IsSeparator`.

```

  ⊢ CategoryTheory.IsDetector PUnit.{u_1 + 1}
```

**56.** Grades 0 and 0. The shortest.
First reader: If finiteness is a local property then it holds for localisations. One part of the hypothesis.
Second reader: Assumes finiteness of ring maps is local in a sense that fails, since localisations are not finite. The hypothesis never holds.
From `RingHom.PropertyIsLocal.HoldsForLocalizationAway` and `RingHom.finite_containsIdentities`. Gone: `RingHom.ContainsIdentities`.

```
(h1 : RingHom.PropertyIsLocal @RingHom.Finite)
  ⊢ RingHom.HoldsForLocalizationAway @RingHom.Finite
```

**57.** Grades 0 and 0. The shortest.
First reader: The empty theory is finitely satisfiable. Nothing.
Second reader: The empty theory is finitely satisfiable. There is nothing to satisfy.
From `FirstOrder.Language.Theory.IsSatisfiable.isFinitelySatisfiable` and `FirstOrder.Language.Theory.isSatisfiable_empty`. Gone: `FirstOrder.Language.Theory.IsSatisfiable`.

```
(x1 : FirstOrder.Language)
  ⊢ ∅.IsFinitelySatisfiable
```

**58.** Grades 1 and 1. Random, notions with 5 to 59 mentions.
First reader: On points fixed by f^(m+n), f^m and f^n are inverse to each other. Small, pleasant, ordinary.
Second reader: The m-th and n-th iterates are inverse to each other on points fixed by their composite. Small, usable.
From `Function.Commute.invOn_fixedPoints_comp` and `Function.Commute.iterate_iterate_self`. Gone: `Function.Commute`.

```
(A : Type u_1) (x1 : A → A) (x2 : ℕ) (x3 : ℕ)
  ⊢ Set.InvOn x1^[x2] x1^[x3] (Function.fixedPoints (x1^[x2] ∘ x1^[x3])) (Function.fixedPoints (x1^[x2] ∘ x1^[x3]))
```

**59.** Grades 0 and 1. The shortest.
First reader: A one-vertex subgraph is connected. Nothing.
Second reader: A subgraph consisting of one vertex is connected. Trivial base case that gets used.
From `SimpleGraph.Subgraph.Connected.preconnected` and `SimpleGraph.Subgraph.singletonSubgraph_connected`. Gone: `SimpleGraph.Subgraph.Connected`.

```
(A : Type u_1) (x1 : SimpleGraph A) (x2 : A)
  ⊢ (x1.singletonSubgraph x2).Preconnected
```

**60.** Grades 0 and 1. The shortest.
First reader: The theory of simple graphs has finite satisfiability: a simple graph exists. Nothing.
Second reader: The axioms of simple graphs are finitely satisfiable. Amounts to saying that some graph exists; small.
From `FirstOrder.Language.Theory.IsSatisfiable.isFinitelySatisfiable` and `FirstOrder.Language.Theory.simpleGraph_isSatisfiable`. Gone: `FirstOrder.Language.Theory.IsSatisfiable`.

```

  ⊢ FirstOrder.Language.Theory.simpleGraph.IsFinitelySatisfiable
```

**61.** Grades 0 and 0. Random, from everything that passed.
First reader: The spectrum of 0 is finite. It has at most one element.
Second reader: The spectrum of zero is finite. It has at most the element zero, so this is a weakened triviality.
From `IsIdempotentElem.finite_spectrum` and `IsIdempotentElem.zero`. Gone: `IsIdempotentElem`.

```
(A : Type u_1) (B : Type u_2) [Field A] [Ring B] [Algebra A B]
  ⊢ (spectrum A 0).Finite
```

**62.** Grades 0 and 0. Random, from everything that passed.
First reader: On a one-point type all distances between values are 0. Nothing.
Second reader: On a type with at most one element, two distances are equal because both are zero. Degenerate.
From `Congruent.edist_eq` and `Congruent.of_subsingleton_index`. Gone: `Congruent`.

```
(A : Type u_1) (B : Type u_2) (C : Type u_3) [PseudoEMetricSpace B] [PseudoEMetricSpace C] [Subsingleton A] (x1 : A → B) (x2 : A → C) (x3 : A) (x4 : A)
  ⊢ edist (x1 x3) (x1 x4) = edist (x2 x3) (x2 x4)
```

**63.** Grades 1 and 0. Random, from everything that passed.
First reader: A strictly concave, strictly decreasing function composed with exp is strictly concave. Ordinary; one hypothesis is always true.
Second reader: A strictly concave decreasing function composed with exp is strictly concave. Carries the always-true hypothesis that exp is injective.
From `StrictConcaveOn.comp_strictConvexOn` and `strictConvexOn_exp`. Gone: `StrictConvexOn`.

```
(A : Type u_1) [AddCommMonoid A] [PartialOrder A] [SMul ℝ A] (x1 : ℝ → A) (h1 : StrictConcaveOn ℝ (Real.exp '' Set.univ) x1) (h2 : StrictAntiOn x1 (Real.exp '' Set.univ)) (h3 : Set.InjOn Real.exp Set.univ)
  ⊢ StrictConcaveOn ℝ Set.univ (x1 ∘ Real.exp)
```

**64.** Grades 1 and 1. Random, notions with 5 to 59 mentions.
First reader: The negative of an upper semicontinuous function is lower semicontinuous. Ordinary, in raw spelling.
Second reader: The negative of an upper semicontinuous function is lower semicontinuous at each point, with the definition written out. Ordinary lemma.
From `Semicontinuous.semicontinuousAt` and `UpperSemicontinuous.neg`. Gone: `Semicontinuous`.

```
(A : Type u_1) (B : Type u_2) [TopologicalSpace A] [PartialOrder B] [AddCommGroup B] [IsOrderedAddMonoid B] (x1 : A → B) (h1 : UpperSemicontinuous x1) (x2 : A)
  ⊢ SemicontinuousAt (fun (x1_1 : A) (x2 : B) => (-x1) x1_1 > x2) x2
```

**65.** Grades 1 and 1. Random, notions with 5 to 59 mentions.
First reader: The matrix belonging to a basis of a Lie subalgebra is non-degenerate on one side. May be part of the definition.
Second reader: The Cartan matrix attached to a basis of a Lie subalgebra has no kernel on one side. Judged by names; possibly built in.
From `Matrix.Nondegenerate.separatingRight` and `LieAlgebra.Basis.nondegen`. Gone: `Matrix.Nondegenerate`.

```
(A : Type u_1) (B : Type u_2) (C : Type u_3) [Finite A] [CommRing B] [LieRing C] [LieAlgebra B C] (x1 : LieSubalgebra B C) (x2 : LieAlgebra.Basis A x1)
  ⊢ x2.A.SeparatingRight
```

**66.** Grades 1 and 1. Random, notions with 5 to 59 mentions.
First reader: The quotient map of a covering action is locally injective. Every covering map is.
Second reader: A covering map that is a quotient by a group action is locally injective. Ordinary consequence.
From `IsLocalHomeomorph.isLocallyInjective` and `IsQuotientCoveringMap.isLocalHomeomorph`. Gone: `IsLocalHomeomorph`.

```
(A : Type u_1) (B : Type u_2) [TopologicalSpace A] [TopologicalSpace B] (x1 : A → B) (C : Type u_3) [Group C] [MulAction C A] (h1 : IsQuotientCoveringMap x1 C)
  ⊢ IsLocallyInjective x1
```

**67.** Grades 0 and 0. The shortest.
First reader: Finite presentation can be checked on a cover, given a hypothesis that is itself a known fact.
Second reader: Finite presentation can be checked on a localisation cover. Good fact, but the hypothesis is always true and not needed.
From `RingHom.OfLocalizationSpanTarget.ofLocalizationSpan` and `RingHom.finitePresentation_ofLocalizationSpanTarget`. Gone: `RingHom.OfLocalizationSpanTarget`.

```
(h1 : RingHom.StableUnderCompositionWithLocalizationAwaySource @RingHom.FinitePresentation)
  ⊢ RingHom.OfLocalizationSpan @RingHom.FinitePresentation
```

**68.** Grades 1 and 1. The shortest.
First reader: The first infinite cardinal is at most the cardinal of a universe. Ordinary.
Second reader: The cardinal of a universe is infinite. Small fact needed next to its regularity and limit property.
From `Cardinal.IsStrongLimit.aleph0_le` and `Cardinal.IsStrongLimit.univ`. Gone: `Cardinal.IsStrongLimit`.

```

  ⊢ Cardinal.aleph0 ≤ Cardinal.univ.{u_1, u_2}
```

**69.** Grades 0 and 0. Random, from everything that passed.
First reader: Measurability is unchanged by composing with the identity. Nothing.
Second reader: If the identity preserves measure, the two measures are equal, so measurability agrees for both. A disguise.
From `MeasureTheory.MeasurePreserving.aestronglyMeasurable_comp_iff` and `MeasurableEmbedding.id`. Gone: `MeasurableEmbedding`.

```
(A : Type u_1) (B : Type u_2) [TopologicalSpace B] [MeasurableSpace A] (x1 : MeasureTheory.Measure A) (x2 : MeasureTheory.Measure A) (h1 : MeasureTheory.MeasurePreserving id x1 x2) (x3 : A → B)
  ⊢ MeasureTheory.AEStronglyMeasurable (x3 ∘ id) x1 ↔ MeasureTheory.AEStronglyMeasurable x3 x2
```

**70.** Grades 0 and 0. The shortest.
First reader: A graph with one vertex is bipartite. Nothing.
Second reader: A graph on one vertex is bipartite. No edges to check, and non-emptiness is not needed.
From `SimpleGraph.IsTree.isBipartite` and `SimpleGraph.IsTree.of_subsingleton`. Gone: `SimpleGraph.IsTree`.

```
(A : Type u_1) (x1 : SimpleGraph A) [Nonempty A] [Subsingleton A]
  ⊢ x1.IsBipartite
```

**71.** Grades 1 and 2. Mathlib, with a description.
First reader: A positive real power tends to infinity. Basic calculus lemma.
Second reader: For a positive exponent, x to that power tends to infinity. Clean basic limit that analysis texts state.
The theorem `tendsto_rpow_atTop`.

```
(x1 : ℝ) (h1 : 0 < x1)
  ⊢ Filter.Tendsto (fun (x : ℝ) => x ^ x1) Filter.atTop Filter.atTop
```

**72.** Grades 1 and 1. Mathlib, with a description.
First reader: The inverse of the conjugate golden ratio is minus the golden ratio. Basic identity.
Second reader: The inverse of the conjugate golden ratio is minus the golden ratio. Small computational identity.
The theorem `Real.inv_goldenConj`.

```

  ⊢ Real.goldenConj⁻¹ = -Real.goldenRatio
```

**73.** Grades 0 and 0. Random, notions with 5 to 59 mentions.
First reader: Baire theorem for a finite dense set in a T1 space. Then the space is finite and nothing is left.
Second reader: A Baire-type density claim, but a finite dense set in a T1 space forces the space finite and discrete. Content disappears.
From `IsGδ.dense_iUnion_interior_of_closed` and `Set.Finite.isGδ`. Gone: `IsGδ`.

```
(A : Type u_1) (B : Sort u_2) [TopologicalSpace A] [BaireSpace A] [Countable B] (x1 : Set A) [FirstCountableTopology A] [T1Space A] (h1 : x1.Finite) (h2 : Dense x1) (x2 : B → Set A) [∀ (i : B), IsClosed (x2 i)] (h3 : x1 ⊆ ⋃ (i : B), x2 i)
  ⊢ Dense (⋃ (i : B), interior (x2 i))
```

**74.** Grades 1 and 1. Random, notions with 5 to 59 mentions.
First reader: A spanning set contains a base, written with complements. Ordinary.
Second reader: Every spanning set of a matroid contains a base, phrased with complements. Useful ordinary lemma.
From `Matroid.Coindep.exists_subset_compl_isBase` and `Matroid.Spanning.compl_coindep`. Gone: `Matroid.Coindep`.

```
(A : Type u_1) (x1 : Matroid A) (x2 : Set A) (h1 : x1.Spanning x2)
  ⊢ ∃ (B : Set A), x1.IsBase B ∧ x1.E \ x2 ⊆ x1.E \ B
```

**75.** Grades 0 and 0. Random, notions with 5 to 59 mentions.
First reader: A maximal graph containing H is complete, so nothing lies strictly above it. The hypotheses never hold.
Second reader: A maximal graph containing a given graph is complete, so no graph lies strictly above it. The hypotheses never hold together.
From `SimpleGraph.Free.killCopies_eq_left` and `Maximal.not_prop_of_gt`. Gone: `SimpleGraph.Free`.

```
(A : Type u_1) (B : Type u_2) (x1 : SimpleGraph A) (x2 : SimpleGraph B) (x3 : SimpleGraph A) (h1 : Maximal x2.IsContained x3) (h2 : x3 < x1)
  ⊢ x1.killCopies x2 = x1
```

**76.** Grades 1 and 1. Mathlib, with a description.
First reader: Finite type passes to localisations. Ordinary and useful.
Second reader: Finite type ring maps stay of finite type after localisation. Standard permanence lemma.
The theorem `RingHom.finiteType_localizationPreserves`.

```

  ⊢ RingHom.LocalizationPreserves @RingHom.FiniteType
```

**77.** Grades 1 and 1. Random, from everything that passed.
First reader: A minimal closed set in a T0 space is measurable when points are. It has at most one point.
Second reader: A minimal closed set in a T0 space is measurable. The real point is that it has at most one element.
From `Set.Subsingleton.measurableSet` and `minimal_nonempty_closed_subsingleton`. Gone: `Set.Subsingleton`.

```
(A : Type u_1) [TopologicalSpace A] [T0Space A] [MeasurableSpace A] [MeasurableSingletonClass A] (x1 : Set A) [IsClosed x1] (h1 : ∀ t ⊆ x1, t.Nonempty → IsClosed t → t = x1)
  ⊢ MeasurableSet x1
```

**78.** Grades 1 and 1. Random, notions with 5 to 59 mentions.
First reader: Associated elements have the same factors up to units. Ordinary.
Second reader: Associated elements have matching prime factors up to units. Ordinary lemma on unique factorisation.
From `Multiset.exists_mem_of_rel_of_mem` and `UniqueFactorizationMonoid.factors_rel_of_associated`. Gone: `Multiset.Rel`.

```
(A : Type u_1) [CommMonoidWithZero A] [UniqueFactorizationMonoid A] (x1 : A) (x2 : A) (h1 : Associated x1 x2) (x3 : A) (h2 : x3 ∈ UniqueFactorizationMonoid.factors x1)
  ⊢ ∃ b ∈ UniqueFactorizationMonoid.factors x2, Associated x3 b
```

**79.** Grades 0 and 0. The shortest.
First reader: The Cartan matrix of a Dynkin type has a Dynkin type. Nothing.
Second reader: The Cartan matrix of a Dynkin type has a Dynkin type. By its name, just the definition.
From `Matrix.IsOfDynkinType.hasDynkinType` and `Matrix.isOfDynkinType_cartanMatrix`. Gone: `Matrix.IsOfDynkinType`.

```
(x1 : CartanMatrix.DynkinType)
  ⊢ x1.cartanMatrix.HasDynkinType
```

**80.** Grades 0 and 1. Mathlib, with a description.
First reader: A closed interval is the half-open one with its end added. Only spelling.
Second reader: A closed interval is the half-open one with its right end added. Bookkeeping, but often used.
The theorem `Finset.Icc_eq_cons_Ico`.

```
(A : Type u_2) [PartialOrder A] [LocallyFiniteOrder A] (x1 : A) (x2 : A) (h1 : x1 ≤ x2)
  ⊢ Finset.Icc x1 x2 = Finset.cons x2 (Finset.Ico x1 x2) ⋯
```

**81.** Grades 0 and 0. Random, notions with 5 to 59 mentions.
First reader: A closed upper set is open inside a subset that is not visible. As written it says nothing I can use.
Second reader: A closed ray is open in a subtype, presumably its own closure, where it is everything. Nothing is said.
From `IsLocallyClosed.isOpen_preimage_val_closure` and `isLocallyClosed_Ici`. Gone: `IsLocallyClosed`.

```
(A : Type u_1) [TopologicalSpace A] [Preorder A] [ClosedIciTopology A] (x1 : A)
  ⊢ IsOpen (Subtype.val ⁻¹' Set.Ici x1)
```

**82.** Grades 0 and 1. The shortest.
First reader: In a star every vertex is reached from the centre. Holds by construction.
Second reader: In a star graph the centre reaches every vertex. Trivial but usable step to connectedness.
From `SimpleGraph.Reachable.of_isUniversal` and `SimpleGraph.isUniversal_starGraph_self`. Gone: `SimpleGraph.IsUniversal`.

```
(A : Type u_1) (x1 : A) (x2 : A)
  ⊢ (SimpleGraph.starGraph x1).Reachable x1 x2
```

**83.** Grades 0 and 1. Random, notions with 5 to 59 mentions.
First reader: Orbits are not empty. Nothing.
Second reader: Every orbit of a group action is non-empty. Small step towards orbits forming a partition.
From `Setoid.nonempty_of_mem_partition` and `MulAction.IsPartition.of_orbits`. Gone: `Setoid.IsPartition`.

```
(A : Type u_1) (B : Type u_2) [Group B] [MulAction B A] (x1 : Set A) (h1 : x1 ∈ Set.range fun (a : A) => MulAction.orbit B a)
  ⊢ x1.Nonempty
```

**84.** Grades 1 and 1. Random, from everything that passed.
First reader: Left multiplication by an element is uniformly continuous when it is an isometry. Ordinary.
Second reader: If left multiplications are isometries, each is uniformly continuous. Immediate, sometimes needed.
From `Isometry.uniformContinuous` and `isometry_mul_left`. Gone: `Isometry`.

```
(A : Type u_1) [Mul A] [PseudoEMetricSpace A] [IsIsometricSMul A A] (x1 : A)
  ⊢ UniformContinuous fun (x : A) => x1 * x
```

**85.** Grades 2 and 2. Random, notions with 5 to 59 mentions.
First reader: The spectrum of an element of a real Banach-type algebra depends upper semicontinuously on it, for non-negative values. Standard proposition.
Second reader: In a real Banach-type algebra the non-negative spectrum varies upper semicontinuously with the element. Good statement in spectral theory.
From `Semicontinuous.semicontinuousOn` and a theorem that Sprint 16 keeps back. Gone: `Semicontinuous`.

```
(A : Type u_1) [NormedRing A] [NormedAlgebra ℝ A] [HasSummableGeomSeries A] (x1 : Set A)
  ⊢ SemicontinuousOn (fun (x : A) (t : Set NNReal) => t ∈ nhdsSet (spectrum NNReal x)) x1
```

**86.** Grades 0 and 0. The shortest.
First reader: On a one-point type every filter is countably generated. Nothing.
Second reader: On a type with at most one element every filter is countably generated. Degenerate, same as number 22.
From `Filter.Subsingleton.isCountablyGenerated` and `Filter.Subsingleton.of_subsingleton`. Gone: `Filter.Subsingleton`.

```
(A : Type u_1) [Subsingleton A] (x1 : Filter A)
  ⊢ x1.IsCountablyGenerated
```

**87.** Grades 1 and 1. Random, notions with 5 to 59 mentions.
First reader: A chosen inverse on a set is also an inverse from the other side under injectivity. Ordinary.
Second reader: A chosen inverse of f really undoes f on a set where f is injective, given mapping conditions. Bookkeeping lemma.
From `Set.InjOn.rightInvOn_of_leftInvOn` and `Set.SurjOn.rightInvOn_invFunOn`. Gone: `Set.LeftInvOn`.

```
(A : Type u_1) (B : Type u_2) [Nonempty A] (x1 : Set A) (x2 : Set B) (x3 : A → B) (x4 : Set A) (h1 : Set.InjOn x3 x1) (h2 : Set.SurjOn x3 x4 x2) (h3 : Set.MapsTo x3 x1 x2) (h4 : Set.MapsTo (Function.invFunOn x3 x4) x2 x1)
  ⊢ Set.RightInvOn x3 (Function.invFunOn x3 x4) x1
```

**88.** Grades 0 and 0. The shortest.
First reader: A graph with one vertex is bipartite. Nothing.
Second reader: A graph on one vertex is bipartite. No edges, and non-emptiness is not needed; same as number 70.
From `SimpleGraph.IsTree.isBipartite` and `SimpleGraph.IsTree.of_subsingleton`. Gone: `SimpleGraph.IsTree`.

```
(A : Type u_1) [Nonempty A] [Subsingleton A] (x1 : SimpleGraph A)
  ⊢ x1.IsBipartite
```

**89.** Grades 1 and 1. The shortest.
First reader: Finite presentation passes to localisation at one element. Ordinary.
Second reader: Finite presentation of a ring map survives localisation at one element. Standard permanence lemma.
From `RingHom.PropertyIsLocal.localizationAwayPreserves` and `RingHom.finitePresentation_isLocal`. Gone: `RingHom.PropertyIsLocal`.

```

  ⊢ RingHom.LocalizationAwayPreserves @RingHom.FinitePresentation
```

**90.** Grades 1 and 1. Random, notions with 5 to 59 mentions.
First reader: A finite clique has a perfect matching exactly if its size is even, written through an indexing map. Ordinary.
Second reader: A finite clique has a perfect matching exactly when its size is even. Nice, but wrapped in an indexed family.
From `SimpleGraph.IsClique.even_iff_exists_isMatching` and `Pairwise.range_pairwise`. Gone: `SimpleGraph.IsClique`.

```
(A : Type u_1) (B : Type u_2) (x1 : SimpleGraph A) (x2 : B → A) (h1 : Pairwise (Function.onFun x1.Adj x2)) (h2 : (Set.range x2).Finite)
  ⊢ Even (Set.range x2).ncard ↔ ∃ (M : x1.Subgraph), M.verts = Set.range x2 ∧ M.IsMatching
```

**91.** Grades 1 and 1. The shortest.
First reader: The maximal chain given by Zorn's lemma is a chain. One part of a known theorem.
Second reader: The chosen maximal chain is a chain. Needed half of the maximality principle; the interesting half is absent.
From `IsMaxChain.isChain` and `maxChain_spec`. Gone: `IsMaxChain`.

```
(A : Type u_1) (x1 : A → A → Prop)
  ⊢ IsChain x1 (maxChain x1)
```

**92.** Grades 1 and 1. Random, from everything that passed.
First reader: A decreasing function that has a limit at the infimum has that limit as supremum. Ordinary.
Second reader: For a decreasing function on a set, the limit at the infimum is the supremum of its values. Useful ordinary lemma.
From `IsGLB.isLUB_of_tendsto` and `Real.isGLB_sInf`. Gone: `IsGLB`.

```
(A : Type u_1) [Preorder A] [TopologicalSpace A] [OrderClosedTopology A] (x1 : ℝ → A) (x2 : Set ℝ) (x3 : A) (h1 : AntitoneOn x1 x2) (h2 : x2.Nonempty) (h3 : BddBelow x2) (h4 : Filter.Tendsto x1 (nhdsWithin (sInf x2) x2) (nhds x3))
  ⊢ IsLUB (x1 '' x2) x3
```

**93.** Grades 1 and 1. Random, notions with 5 to 59 mentions.
First reader: Under a mixed embedding the place below is real. Close to the definition.
Second reader: If an embedding is complex but real on the smaller field, the place below is real. Close to the definition, usable.
From `NumberField.InfinitePlace.IsRamified.liesOver_isReal_under` and `NumberField.ComplexEmbedding.IsMixed.mk_isRamified`. Gone: `NumberField.InfinitePlace.IsRamified`.

```
(A : Type u_1) [Field A] (B : Type u_2) [Field B] [Algebra A B] (x1 : B →+* ℂ) (x2 : NumberField.InfinitePlace A) [(NumberField.InfinitePlace.mk x1).LiesOver x2] (h1 : NumberField.ComplexEmbedding.IsMixed A x1)
  ⊢ x2.IsReal
```

**94.** Grades 0 and 0. Random, notions with 5 to 59 mentions.
First reader: A finite set with a subset of two elements is not empty. Nothing.
Second reader: A finite set containing a set with two elements is non-empty. Much is assumed for almost nothing.
From `Finset.Nontrivial.nonempty` and `Set.Nontrivial.mono`. Gone: `Finset.Nontrivial`.

```
(A : Type u_1) (x1 : Finset A) (x2 : Set A) (h1 : x2.Nontrivial) (h2 : x2 ⊆ ↑x1)
  ⊢ x1.Nonempty
```

**95.** Grades 0 and 0. Random, from everything that passed.
First reader: A coloop lies in a spanning set, with two size conditions that are not needed.
Second reader: A coloop lies in every spanning set. The finiteness and rank-size hypotheses are not needed.
From `Matroid.IsColoop.mem_of_isBase` and `Matroid.Spanning.isBase_of_le_cRank_of_finite`. Gone: `Matroid.IsBase`.

```
(A : Type u_1) (x1 : Matroid A) (x2 : A) (x3 : Set A) (h1 : x1.IsColoop x2) (h2 : x1.Spanning x3) (h3 : Cardinal.mk ↑x3 ≤ x1.cRank) (h4 : x3.Finite)
  ⊢ x2 ∈ x3
```

**96.** Grades 0 and 0. Random, from everything that passed.
First reader: Every element has a lower bound, namely itself. Nothing.
Second reader: A constant has a lower bound along any filter. Take the constant itself.
From `Filter.IsBoundedUnder.eventually_ge` and `Filter.isBoundedUnder_const`. Gone: `Filter.IsBoundedUnder`.

```
(A : Type u_1) (B : Type u_2) [Preorder A] (x1 : Filter B) (x2 : A)
  ⊢ ∃ (a : A), ∀ᶠ (x : B) in x1, a ≤ x2
```

**97.** Grades 1 and 2. Random, notions with 5 to 59 mentions.
First reader: A sequentially compact set is complete when the uniformity has a countable base. Ordinary textbook remark.
Second reader: A sequentially compact set in a uniform space with countable base is complete. Clean general form of a metric space proposition.
From `IsComplete.completeSpace_coe` and `IsSeqCompact.isComplete`. Gone: `IsComplete`.

```
(A : Type u_1) [UniformSpace A] (x1 : Set A) [(uniformity A).IsCountablyGenerated] (h1 : IsSeqCompact x1)
  ⊢ CompleteSpace ↑x1
```

**98.** Grades 0 and 0. Mathlib, with a description.
First reader: In a cancellative structure every element is regular. Definition.
Second reader: In a cancellative structure every element is cancellable. The definition spelled out.
The theorem `IsRegular.all`.

```
(A : Type u_2) [Mul A] [IsCancelMul A] (x1 : A)
  ⊢ IsRegular x1
```

**99.** Grades 1 and 2. The shortest.
First reader: A path component is connected. Ordinary.
Second reader: The path component of a point is connected. Clean basic fact relating the two notions of connectedness.
From `IsPathConnected.isConnected` and `isPathConnected_pathComponent`. Gone: `IsPathConnected`.

```
(A : Type u_1) [TopologicalSpace A] (x1 : A)
  ⊢ IsConnected (pathComponent x1)
```

**100.** Grades 1 and 1. Mathlib, with a description.
First reader: Divisibility is transitive. Basic.
Second reader: Divisibility is transitive wherever multiplication is associative. Basic one-line property, constantly used.
The theorem `instIsTransDvd`.

```
(A : Type u_1) [Semigroup A]
  ⊢ IsTrans A Dvd.dvd
```

**101.** Grades 0 and 0. The shortest.
First reader: The empty set is measurable in the sense of Baire. Nothing.
Second reader: The empty set is Baire measurable. True for any sigma-algebra; nothing specific is said.
From `IsMeagre.baireMeasurableSet` and `IsMeagre.empty`. Gone: `IsMeagre`.

```
(A : Type u_1) [TopologicalSpace A]
  ⊢ BaireMeasurableSet ∅
```

**102.** Grades 1 and 1. The shortest.
First reader: The predecessor function is computable. Basic.
Second reader: The predecessor function is partial recursive. A building block for computability proofs.
From `Nat.Partrec.of_primrec` and `Nat.Primrec.pred`. Gone: `Nat.Primrec`.

```

  ⊢ Nat.Partrec ↑Nat.pred
```

**103.** Grades 0 and 1. Random, notions with 5 to 59 mentions.
First reader: A countable intersection of open sets can be indexed by the natural numbers. Only a renumbering.
Second reader: A countable intersection of open sets can be written as the intersection of a sequence of open sets. Reindexing lemma.
From `IsGδ.eq_iInter_nat` and `IsGδ.biInter_of_isOpen`. Gone: `IsGδ`.

```
(A : Type u_1) (B : Type u_2) [TopologicalSpace A] (x1 : Set B) (x2 : B → Set A) (h1 : x1.Countable) (h2 : ∀ i ∈ x1, IsOpen (x2 i))
  ⊢ ∃ (f : ℕ → Set A), (∀ (n : ℕ), IsOpen (f n)) ∧ ⋂ i ∈ x1, x2 i = ⋂ (n : ℕ), f n
```

**104.** Grades 2 and 2. Random, notions with 5 to 59 mentions.
First reader: In a balanced category with pullbacks, subobjects are determined by the maps from a separating family that factor through them. Clean proposition.
Second reader: In a balanced category with pullbacks, a subobject is determined by which maps from a separating family factor through it. Clean and useful.
From `CategoryTheory.Subobject.eq_of_isDetecting` and `CategoryTheory.ObjectProperty.IsSeparating.isDetecting`. Gone: `CategoryTheory.ObjectProperty.IsDetecting`.

```
(A : Type u_1) [CategoryTheory.Category.{u_2, u_1} A] [CategoryTheory.Limits.HasPullbacks A] (x1 : CategoryTheory.ObjectProperty A) [CategoryTheory.Balanced A] (h1 : x1.IsSeparating) (x2 : A) (x3 : CategoryTheory.Subobject x2) (x4 : CategoryTheory.Subobject x2) (h2 : ∀ (G : A), x1 G → ∀ {f : G ⟶ x2}, x3.Factors f ↔ x4.Factors f)
  ⊢ x3 = x4
```

**105.** Grades 0 and 1. Random, from everything that passed.
First reader: Every element lies in an equivalence class. Definition.
Second reader: Every element lies in some equivalence class. The easy half of classes forming a partition.
From `ExistsUnique.exists` and `Setoid.classes_eqv_classes`. Gone: `ExistsUnique`.

```
(A : Type u_1) [inst1 : Setoid A] (x1 : A)
  ⊢ ∃ x ∈ inst1.classes, x1 ∈ x
```

**106.** Grades 0 and 1. The shortest.
First reader: An irreducible component is not empty. Nothing.
Second reader: The irreducible component of a point is non-empty. It contains the point; small but needed.
From `IsIrreducible.nonempty` and `isIrreducible_irreducibleComponent`. Gone: `IsIrreducible`.

```
(A : Type u_1) [TopologicalSpace A] (x1 : A)
  ⊢ (irreducibleComponent x1).Nonempty
```

**107.** Grades 0 and 0. Random, notions with 5 to 59 mentions.
First reader: n-1 is below some row of the Ackermann function. The first row does it.
Second reader: Some Ackermann row dominates the predecessor function. Already the row n plus 1 does, so nothing is said.
From `exists_lt_ack_of_nat_primrec` and `Nat.Primrec.pred`. Gone: `Nat.Primrec`.

```

  ⊢ ∃ (m : ℕ), ∀ (n : ℕ), n.pred < ack m n
```

**108.** Grades 0 and 0. Random, notions with 5 to 59 mentions.
First reader: In a one-vertex graph every walk has length 0. Nothing.
Second reader: In a graph with one vertex every walk has length zero, written as cardinality minus one. A disguise.
From `SimpleGraph.Walk.IsHamiltonian.length_eq` and `SimpleGraph.Walk.IsHamiltonian.of_subsingleton`. Gone: `SimpleGraph.Walk.IsHamiltonian`.

```
(A : Type u_1) [DecidableEq A] [Subsingleton A] (x1 : SimpleGraph A) (x2 : A) (x3 : A) (x4 : x1.Walk x2 x3) [Fintype A]
  ⊢ x4.length = Fintype.card A - 1
```

**109.** Grades 1 and 1. The shortest.
First reader: A von Neumann ordinal is a transitive set. Basic fact.
Second reader: The von Neumann set of an ordinal is transitive. Basic property expected of the construction.
From `ZFSet.IsOrdinal.isTransitive` and `ZFSet.isOrdinal_toZFSet`. Gone: `ZFSet.IsOrdinal`.

```
(x1 : Ordinal.{u_1})
  ⊢ x1.toZFSet.IsTransitive
```

**110.** Grades 1 and 2. Random, from everything that passed.
First reader: A continuous function that is trivial off a compact set is bounded. Ordinary.
Second reader: A continuous function vanishing (or trivial) outside a compact set is bounded. Clean basic fact, stated for normed groups.
From `HasCompactMulSupport.exists_bound_of_continuous` and `HasCompactMulSupport.of_mulSupport_subset_isCompact`. Gone: `HasCompactMulSupport`.

```
(A : Type u_1) (B : Type u_2) [SeminormedGroup B] [TopologicalSpace A] (x1 : A → B) (x2 : Set A) [R1Space A] (h1 : IsCompact x2) (h2 : Function.mulSupport x1 ⊆ x2) (h3 : Continuous x1)
  ⊢ ∃ (C : ℝ), ∀ (x : A), ‖x1 x‖ ≤ C
```

**111.** Grades 0 and 1. Random, notions with 5 to 59 mentions.
First reader: The members of a basis cover the space. Part of the definition.
Second reader: The members of a topological basis cover the space. Ordinary first property.
From `TopologicalSpace.IsOpenCover.iSup_set_eq_univ` and `TopologicalSpace.Opens.IsBasis.isOpenCover`. Gone: `TopologicalSpace.IsOpenCover`.

```
(A : Type u_1) [TopologicalSpace A] (x1 : Set (TopologicalSpace.Opens A)) (h1 : TopologicalSpace.Opens.IsBasis x1)
  ⊢ ⋃ (i : ↑x1), ↑↑i = Set.univ
```

**112.** Grades 0 and 0. The shortest.
First reader: The empty cycle is nontrivial exactly if it is not trivial. Nothing.
Second reader: For the empty cycle, nontrivial means not subsingleton. Both sides are simply false.
From `Cycle.Nodup.nontrivial_iff` and `Cycle.nodup_nil`. Gone: `Cycle.Nodup`.

```
(A : Type u_1)
  ⊢ Cycle.nil.Nontrivial ↔ ¬Cycle.nil.Subsingleton
```

**113.** Grades 0 and 0. The shortest.
First reader: A connected category is connected. Repetition.
Second reader: A category is preconnected if it is preconnected for every pair of objects. The hypothesis is the conclusion.
From `CategoryTheory.zigzag_isPreconnected` and `CategoryTheory.isPreconnected_zigzag`. Gone: `CategoryTheory.Zigzag`.

```
(A : Type u_1) [CategoryTheory.Category.{u_2, u_1} A] [∀ (j₁ j₂ : A), CategoryTheory.IsPreconnected A]
  ⊢ CategoryTheory.IsPreconnected A
```

**114.** Grades 1 and 2. Mathlib, with a description.
First reader: A finite sum over a product is an iterated sum. Basic rule.
Second reader: A finite sum over a product set equals the iterated sum. Basic rule, clean and used everywhere.
The theorem `Finset.sum_product`.

```
(A : Type u_3) (B : Type u_4) (C : Type u_5) [AddCommMonoid B] (x1 : Finset C) (x2 : Finset A) (x3 : C × A → B)
  ⊢ ∑ x ∈ x1 ×ˢ x2, x3 x = ∑ x ∈ x1, ∑ y ∈ x2, x3 (x, y)
```

**115.** Grades 1 and 1. The shortest.
First reader: An irreducible component is connected. Ordinary.
Second reader: The irreducible component of a point is connected. Immediate from irreducible implying connected; useful.
From `IsIrreducible.isConnected` and `isIrreducible_irreducibleComponent`. Gone: `IsIrreducible`.

```
(A : Type u_1) [TopologicalSpace A] (x1 : A)
  ⊢ IsConnected (irreducibleComponent x1)
```

**116.** Grades 0 and 0. Mathlib, with a description.
First reader: A definition of open lower sections, rewritten with complements.
Second reader: Open lower sections, with the set of points whose value contains b rewritten by a double complement. A definition in disguise.
The theorem `hasOpenLowerSections_iff_isOpen_compl_preimage_Iic_compl`.

```
(A : Type u_1) (B : Type u_2) [TopologicalSpace A] (x1 : A → Set B)
  ⊢ HasOpenLowerSections x1 ↔ ∀ (b : B), IsOpen (x1 ⁻¹' Set.Iic {b}ᶜ)ᶜ
```

**117.** Grades 0 and 1. The shortest.
First reader: A finite matroid stays finite when loops are removed. Nothing.
Second reader: Removing the loops of a finite matroid leaves a finite matroid. Immediate, usable.
From `Matroid.IsRestriction.finite` and `Matroid.removeLoops_isRestriction`. Gone: `Matroid.IsRestriction`.

```
(A : Type u_1) (x1 : Matroid A) [x1.Finite]
  ⊢ x1.removeLoops.Finite
```

**118.** Grades 1 and 1. Random, notions with 5 to 59 mentions.
First reader: For a closed list without repetition, dropping the first or the last entry gives the same cyclic permutation. Ordinary.
Second reader: For a closed list, dropping the first or the last entry gives the same cyclic permutation. Specific but real lemma.
From `List.formPerm_eq_of_isRotated` and `List.IsRotated.dropLast_tail`. Gone: `List.IsRotated`.

```
(A : Type u_1) [DecidableEq A] (x1 : List A) (h1 : x1.dropLast.Nodup) (h2 : x1 ≠ []) (h3 : x1.head h2 = x1.getLast h2)
  ⊢ x1.dropLast.formPerm = x1.tail.formPerm
```

**119.** Grades 1 and 2. The shortest.
First reader: The cardinal of a universe is regular. Correct and ordinary; one half of inaccessibility.
Second reader: The cardinal of a universe is regular. Clean set-theoretic fact, half of its being inaccessible.
From `Cardinal.IsInaccessible.isRegular` and `Cardinal.IsInaccessible.univ`. Gone: `Cardinal.IsInaccessible`.

```

  ⊢ Cardinal.univ.{u_1, u_2}.IsRegular
```

**120.** Grades 1 and 1. Random, notions with 5 to 59 mentions.
First reader: On periodic points of a finite set, exponents of f count only modulo n factorial. Small, pleasant, ordinary.
Second reader: For a periodic point on N elements, iteration counts matter only modulo N factorial. Pleasant, usable lemma.
From `Function.IsPeriodicPt.iterate_mod_apply` and `Function.isPeriodicPt_factorial_card_of_mem_periodicPts`. Gone: `Function.IsPeriodicPt`.

```
(A : Type u_1) [Fintype A] (x1 : A → A) (x2 : A) (h1 : x2 ∈ Function.periodicPts x1) (x3 : ℕ)
  ⊢ x1^[x3 % (Fintype.card A).factorial] x2 = x1^[x3] x2
```
