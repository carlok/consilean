# Sprint 22, level 2: the statements that were read

Two readers graded them in this order without knowing where they come from. Both are Claude: the first knew the plan, the second did not.
The grades are explained in [`sprint-22.md`](../sprint-22.md). Letters are types, and `x1`, `x2` and so on are objects.

| origin | read | 1 or more from both | 2 or more from both | 3 from both | 2 or more from only one |
|---|---:|---:|---:|---:|---:|
| the shortest | 40 | 25 | 2 | 0 | 2 |
| random, notions with 5 to 59 mentions | 40 | 20 | 2 | 0 | 0 |
| random, from everything that passed | 20 | 10 | 1 | 0 | 0 |
| Mathlib, with a description | 20 | 15 | 3 | 0 | 1 |

Of the 80 listed statements, 4 have grade 2 or more from both.

**1.** Grades 0 and 1. Mathlib, with a description.
First reader: A function built from a set function has value 0 at the empty set, which is close to its definition.
Second reader: The pre-variation of any set function vanishes on the empty set. A small evaluation needed when building the variation measure.
The theorem `MeasureTheory.preVariation.empty`.

```
(A : Type u_1) [MeasurableSpace A] (x1 : Set A → ENNReal)
  ⊢ MeasureTheory.preVariationFun x1 ∅ = 0
```

**2.** Grades 1 and 1. The shortest.
First reader: A standard smooth ring map is finitely presentable as a morphism; a routine implication between two notions.
Second reader: A standard smooth ring map is finitely presentable as a morphism of commutative rings. Ordinary implication between finiteness notions.
From `CommRingCat.isFinitelyPresentable_hom` and `RingHom.Smooth.finitePresentation` and `RingHom.IsStandardSmooth.smooth`. Gone: `RingHom.Smooth`, `RingHom.FinitePresentation`.

```
(x1 : CommRingCat) (x2 : CommRingCat) (x3 : x1 ⟶ x2) (h1 : (CommRingCat.Hom.hom x3).IsStandardSmooth)
  ⊢ CategoryTheory.MorphismProperty.isFinitelyPresentable CommRingCat x3
```

**3.** Grades 0 and 0. Random, notions with 5 to 59 mentions.
First reader: A nowhere dense set equals an open set up to a meagre one; take the empty set, so it only says meagre.
Second reader: A nowhere dense set equals an open set up to a meagre set. Take the empty set: only meagreness, disguised by an existential.
From `BaireMeasurableSet.residualEq_isOpen` and `IsMeagre.baireMeasurableSet` and `IsNowhereDense.isMeagre`. Gone: `IsMeagre`, `BaireMeasurableSet`.

```
(A : Type u_1) [TopologicalSpace A] (x1 : Set A) (h1 : IsNowhereDense x1)
  ⊢ ∃ (u : Set A), IsOpen u ∧ x1 =ᵇ u
```

**4.** Grades 0 and 0. Random, from everything that passed.
First reader: An image of the closure of an irreducible set is connected; the Jacobson, closed map and finiteness hypotheses are not needed.
Second reader: Continuous image of the closure of an irreducible set is preconnected. Jacobson, locally closed, closed map and finiteness are all unneeded.
From `Set.Subsingleton.isPreconnected` and `subsingleton_image_closure_of_finite_of_isPreirreducible` and `IsPreirreducible.of_subtype`. Gone: `IsPreirreducible`, `Set.Subsingleton`.

```
(A : Type u_1) [TopologicalSpace A] (B : Type u_2) (x1 : B → A) [TopologicalSpace B] (x2 : Set B) [JacobsonSpace B] (h1 : IsLocallyClosed x2) [PreirreducibleSpace ↑x2] (h2 : Continuous x1) (h3 : IsClosedMap x1) (h4 : (x1 '' x2).Finite)
  ⊢ IsPreconnected (x1 '' closure x2)
```

**5.** Grades 1 and 1. The shortest.
First reader: Adding a unit on the right is injective; ordinary.
Second reader: Adding an additive unit on the right is injective. Ordinary cancellation lemma.
From `IsAddRightRegular.isVAddRegular` and `IsAddRegular.right` and `IsAddUnit.isAddRegular`. Gone: `IsAddRegular`, `IsAddRightRegular`.

```
(A : Type u_1) [AddMonoid A] (x1 : A) (h1 : IsAddUnit x1)
  ⊢ IsVAddRegular A (AddOpposite.op x1)
```

**6.** Grades 1 and 0. Random, notions with 5 to 59 mentions.
First reader: A countably compact set in a uniform space is totally bounded; good fact, but the countability hypothesis is not needed.
Second reader: Countably compact sets in a uniform space are totally bounded. Good fact, but first countability is not needed, so weakened without reason.
From `IsSeqCompact.totallyBounded` and `IsCountablyCompact.isSeqCompact` and `IsCountablyCompact.of_seq_clusterPt`. Gone: `IsSeqCompact`, `IsCountablyCompact`.

```
(A : Type u_1) [UniformSpace A] [FirstCountableTopology A] (x1 : Set A) (h1 : ∀ (x : ℕ → A), (∀ᶠ (n : ℕ) in Filter.atTop, x n ∈ x1) → ∃ a ∈ x1, MapClusterPt a Filter.atTop x)
  ⊢ TotallyBounded x1
```

**7.** Grades 0 and 0. The shortest.
First reader: A Scott open set is inaccessible by directed suprema; that is nearly the definition.
Second reader: A Scott open set is inaccessible by directed suprema. This is half of the definition of the Scott topology, restricted to a family.
From `DirSupInacc.dirSupInaccOn` and `DirSupInacc.of_compl` and `Topology.IsScott.dirSupClosed_of_isClosed`. Gone: `DirSupClosed`, `DirSupInacc`.

```
(A : Type u_1) [Preorder A] (x1 : Set A) (x2 : Set (Set A)) [TopologicalSpace A] [Topology.IsScott A Set.univ] [IsClosed x1ᶜ]
  ⊢ DirSupInaccOn x2 x1
```

**8.** Grades 1 and 1. Random, from everything that passed.
First reader: A map sends points of a given period of its iterate to such points; ordinary.
Second reader: A map sends the points of given period of its own iterate to themselves. Simple commutation lemma.
From `Function.Semiconj.mapsTo_ptsOfPeriod` and `Function.Commute.semiconj` and `Function.Commute.self_iterate`. Gone: `Function.Commute`, `Function.Semiconj`.

```
(A : Type u_1) (x1 : A → A) (x2 : ℕ) (x3 : ℕ)
  ⊢ Set.MapsTo x1 (Function.ptsOfPeriod x1^[x2] x3) (Function.ptsOfPeriod x1^[x2] x3)
```

**9.** Grades 2 and 2. Random, notions with 5 to 59 mentions.
First reader: Special adjoint functor theorem with a small dense subcategory: a cocontinuous functor from a cocomplete well-copowered category has a right adjoint.
Second reader: Special adjoint functor theorem with a small dense subcategory: cocontinuous functors are left adjoints. Substantial, though co-well-poweredness looks superfluous here.
From `CategoryTheory.isLeftAdjoint_of_preservesColimits_of_isSeparating` and `CategoryTheory.ObjectProperty.IsStrongGenerator.isSeparating` and `CategoryTheory.Functor.isStrongGenerator_of_isDense`. Gone: `CategoryTheory.ObjectProperty.IsSeparating`, `CategoryTheory.ObjectProperty.IsStrongGenerator`.

```
(A : Type u_1) [CategoryTheory.Category.{u_2, u_1} A] (B : Type u_3) [CategoryTheory.Category.{u_4, u_3} B] [CategoryTheory.Limits.HasColimitsOfSize.{u_5, u_5, u_2, u_1} A] [CategoryTheory.LocallySmall.{u_5, u_2, u_1} A] [CategoryTheory.LocallySmall.{u_5, u_4, u_3} B] [CategoryTheory.WellPowered.{u_5, u_2, u_1} Aᵒᵖ] (C : Type u_6) [CategoryTheory.Category.{u_7, u_6} C] (x1 : CategoryTheory.Functor C A) [CategoryTheory.ObjectProperty.Small.{u_5, u_2, u_1} (CategoryTheory.ObjectProperty.ofObj x1.obj)] [x1.IsDense] (x2 : CategoryTheory.Functor A B) [CategoryTheory.Limits.PreservesColimitsOfSize.{u_5, u_5, u_2, u_4, u_1, u_3} x2]
  ⊢ x2.IsLeftAdjoint
```

**10.** Grades 1 and 1. Mathlib, with a description.
First reader: A closed thickening is closed; ordinary.
Second reader: The closed thickening of any set is closed. Ordinary basic property of thickenings.
The theorem `Metric.isClosed_cthickening`.

```
(A : Type u) [PseudoEMetricSpace A] (x1 : ℝ) (x2 : Set A)
  ⊢ IsClosed (Metric.cthickening x1 x2)
```

**11.** Grades 2 and 2. Random, notions with 5 to 59 mentions.
First reader: A countably compact set in a metrizable space is closed; clean proposition.
Second reader: In a metrizable (countably generated, separated) uniform space, countably compact sets are closed. Clean textbook corollary.
From `IsComplete.isClosed` and `IsSeqCompact.isComplete` and `IsCountablyCompact.isSeqCompact`. Gone: `IsSeqCompact`, `IsComplete`.

```
(A : Type u_1) [UniformSpace A] [(uniformity A).IsCountablyGenerated] [T0Space A] (x1 : Set A) (h1 : IsCountablyCompact x1)
  ⊢ IsClosed x1
```

**12.** Grades 1 and 0. Random, from everything that passed.
First reader: For a correspondence with open graph, inclusion in a closed set passes to the limit point; ordinary.
Second reader: Open-graph correspondence with values frequently inside a closed set has its value there too. With open graph, closedness is not needed.
From `LowerHemicontinuous.frequently` and `HasOpenLowerSections.lowerHemicontinuous` and `HasOpenCGraph.hasOpenLowerSections`. Gone: `HasOpenLowerSections`, `LowerHemicontinuous`.

```
(A : Type u_1) (B : Type u_2) [TopologicalSpace A] [TopologicalSpace B] (x1 : A → Set B) (h1 : HasOpenCGraph x1) (x2 : A) (x3 : Set B) [IsClosed x3] (h2 : ∃ᶠ (x' : A) in nhds x2, x1 x' ⊆ x3)
  ⊢ x1 x2 ⊆ x3
```

**13.** Grades 0 and 0. The shortest.
First reader: The domain of an everywhere defined function is recursively enumerable; says nothing.
Second reader: The domain of the head function on vectors is recursively enumerable. Head is total, so this concerns the always-true predicate.
From `Partrec.dom_re` and `Nat.Partrec'.to_part` and `Nat.Partrec'.head`. Gone: `Nat.Partrec'`, `Partrec`.

```
(x1 : ℕ)
  ⊢ REPred fun (a : List.Vector ℕ x1.succ) => (↑List.Vector.head a).Dom
```

**14.** Grades 1 and 2. The shortest.
First reader: The finite sets form a Fraisse class; the standard first example.
Second reader: Finite sets, as structures in the empty language, form a Fraïssé class. Clean basic example, fit for a textbook.
From `FirstOrder.Language.IsUltrahomogeneous.age_isFraisse` and `FirstOrder.Language.IsFraisseLimit.ultrahomogeneous` and `FirstOrder.Language.empty.isFraisseLimit_of_countable_infinite`. Gone: `FirstOrder.Language.IsFraisseLimit`, `FirstOrder.Language.IsUltrahomogeneous`.

```
(A : Type u_1) [Countable A] [Infinite A] [FirstOrder.Language.empty.Structure A]
  ⊢ FirstOrder.Language.IsFraisse (FirstOrder.Language.empty.age A)
```

**15.** Grades 0 and 0. Random, notions with 5 to 59 mentions.
First reader: Loops of a restricted matroid are the loops inside it; the properness of the subset is not needed.
Second reader: Loops of a restriction are the loops lying in the restricted set. Strict inclusion is not needed; plain inclusion suffices.
From `Matroid.IsRestriction.isLoop_iff` and `Matroid.IsStrictRestriction.isRestriction` and `Matroid.restrict_isStrictRestriction`. Gone: `Matroid.IsRestriction`, `Matroid.IsStrictRestriction`.

```
(A : Type u_1) (x1 : Matroid A) (x2 : Set A) (x3 : A) (h1 : x2 ⊂ x1.E)
  ⊢ (x1.restrict x2).IsLoop x3 ↔ x3 ∈ (x1.restrict x2).E ∧ x1.IsLoop x3
```

**16.** Grades 1 and 1. Mathlib, with a description.
First reader: The permutation that sorts a permutation is its inverse; small and ordinary.
Second reader: The permutation that sorts a permutation is its inverse. Neat but small.
The theorem `Tuple.sort_perm`.

```
(x1 : ℕ) (x2 : Equiv.Perm (Fin x1))
  ⊢ Tuple.sort ⇑x2 = x2⁻¹
```

**17.** Grades 1 and 1. Random, notions with 5 to 59 mentions.
First reader: The negative of an upper semicontinuous function is lower semicontinuous, in an odd notation.
Second reader: The negative of an upper semicontinuous function is lower semicontinuous, stated only at a point within a set, in unfolded form.
From `SemicontinuousAt.semicontinuousWithinAt` and `Semicontinuous.semicontinuousAt` and `UpperSemicontinuous.neg`. Gone: `Semicontinuous`, `SemicontinuousAt`.

```
(A : Type u_1) (B : Type u_2) [TopologicalSpace A] [PartialOrder B] [AddCommGroup B] [IsOrderedAddMonoid B] (x1 : A → B) (x2 : A) (x3 : Set A) (h1 : UpperSemicontinuous x1)
  ⊢ SemicontinuousWithinAt (fun (x1_1 : A) (x2 : B) => (-x1) x1_1 > x2) x3 x2
```

**18.** Grades 0 and 0. Mathlib, with a description.
First reader: One commutes with every element; says nothing.
Second reader: One times x equals x times one. Unit law spelled out.
The theorem `SemiconjBy.one_left`.

```
(A : Type u_2) [MulOneClass A] (x1 : A)
  ⊢ SemiconjBy 1 x1 x1
```

**19.** Grades 0 and 0. Mathlib, with a description.
First reader: A strict inequality of multiples reflects to the scalars; this is the definition of the class.
Second reader: If scaling a nonnegative element gives a strict inequality, the scalars compare strictly. Exactly the content of the assumed order class.
The theorem `lt_of_smul_lt_smul_of_nonneg_right`.

```
(A : Type u_1) (B : Type u_2) (x1 : A) (x2 : A) (x3 : B) [SMul A B] [Preorder A] [Preorder B] [Zero B] [SMulPosReflectLT A B] (h1 : x1 • x3 < x2 • x3) (h2 : 0 ≤ x3)
  ⊢ x1 < x2
```

**20.** Grades 0 and 0. Random, notions with 5 to 59 mentions.
First reader: Conjugate exponents rewritten through three conversions of numbers; only about notation.
Second reader: Real Hölder conjugates stay conjugate after coercion to extended nonnegative reals. Only about casts.
From `Real.HolderTriple.ennrealOfReal` and `NNReal.HolderTriple.coe` and `Real.HolderConjugate.toNNReal`. Gone: `NNReal.HolderTriple`, `Real.HolderTriple`.

```
(x1 : ℝ) (x2 : ℝ) (h1 : x1.HolderConjugate x2)
  ⊢ (ENNReal.ofReal ↑x1.toNNReal).HolderTriple (ENNReal.ofReal ↑x2.toNNReal) (ENNReal.ofReal ↑1)
```

**21.** Grades 2 and 3. Mathlib, with a description.
First reader: A morphism of schemes is a closed immersion exactly if it is proper and a monomorphism; numbered theorem in textbooks.
Second reader: A morphism of schemes is a closed immersion exactly when it is proper and a monomorphism. Strong, non-obvious, useful characterisation.
The theorem `AlgebraicGeometry.IsClosedImmersion.iff_isProper_and_mono`.

```
(x1 : AlgebraicGeometry.Scheme) (x2 : AlgebraicGeometry.Scheme) (x3 : x1 ⟶ x2)
  ⊢ AlgebraicGeometry.IsClosedImmersion x3 ↔ AlgebraicGeometry.IsProper x3 ∧ CategoryTheory.Mono x3
```

**22.** Grades 1 and 1. Random, notions with 5 to 59 mentions.
First reader: Two models of the same complete theory are both infinite or both finite; ordinary.
Second reader: Two models of the complete theory of a third structure are both infinite or both finite. Ordinary consequence of elementary equivalence.
From `FirstOrder.Language.ElementarilyEquivalent.infinite_iff` and `FirstOrder.Language.Theory.IsComplete.models_elementarily_equivalent` and `FirstOrder.Language.completeTheory.isComplete`. Gone: `FirstOrder.Language.ElementarilyEquivalent`, `FirstOrder.Language.Theory.IsComplete`.

```
(A : Type u_1) (B : Type u_2) [Nonempty A] [Nonempty B] (x1 : FirstOrder.Language) [x1.Structure A] [x1.Structure B] (C : Type u_5) [x1.Structure C] [Nonempty C] [A ⊨ x1.completeTheory C] [B ⊨ x1.completeTheory C]
  ⊢ Infinite A ↔ Infinite B
```

**23.** Grades 1 and 0. Mathlib, with a description.
First reader: The basic sets of ultrafilters are open; ordinary.
Second reader: The ultrafilters containing a given set form an open set. These sets generate the topology by definition.
The theorem `ultrafilter_isOpen_basic`.

```
(A : Type u) (x1 : Set A)
  ⊢ IsOpen {u : Ultrafilter A | x1 ∈ u}
```

**24.** Grades 0 and 1. Mathlib, with a description.
First reader: Composition with the identity functor changes nothing; bookkeeping.
Second reader: Composing a strictly unitary lax functor with the identity gives it back. Ordinary unit law.
The theorem `CategoryTheory.StrictlyUnitaryLaxFunctor.comp_id`.

```
(A : Type u₁) [CategoryTheory.Bicategory A] (B : Type u₂) [CategoryTheory.Bicategory B] (x1 : CategoryTheory.StrictlyUnitaryLaxFunctor A B)
  ⊢ x1.comp (CategoryTheory.StrictlyUnitaryLaxFunctor.id B) = x1
```

**25.** Grades 1 and 1. Random, notions with 5 to 59 mentions.
First reader: Equality of two primitive recursive functions is primitive recursive; ordinary.
Second reader: Equality of two primitive recursive functions is a primitive recursive test. Ordinary closure lemma.
From `PrimrecPred.decide` and `PrimrecRel.comp` and `Primrec.eq`. Gone: `PrimrecPred`, `PrimrecRel`.

```
(A : Type u_1) [Primcodable A] (B : Type u_2) [Primcodable B] (x1 : B → A) (x2 : B → A) [DecidablePred fun (a : B) => x1 a = x2 a] (h1 : Primrec x1) (h2 : Primrec x2)
  ⊢ Primrec fun (a : B) => decide (x1 a = x2 a)
```

**26.** Grades 1 and 1. The shortest.
First reader: The strict part of a preorder on a finite type is well founded; ordinary.
Second reader: On a finite preordered type the strict part is well founded on every set. Ordinary; the separate reflexivity assumption is redundant.
From `Set.PartiallyWellOrderedOn.wellFoundedOn` and `Set.partiallyWellOrderedOn_of_wellQuasiOrdered` and `Finite.wellQuasiOrdered`. Gone: `Set.PartiallyWellOrderedOn`, `WellQuasiOrdered`.

```
(A : Type u_1) [Finite A] (x1 : A → A → Prop) (x2 : Set A) [IsPreorder A x1] [Std.Refl x1]
  ⊢ x2.WellFoundedOn fun (a b : A) => x1 a b ∧ ¬x1 b a
```

**27.** Grades 1 and 1. Mathlib, with a description.
First reader: A finer uniformity on the values gives a finer uniformity of uniform convergence; ordinary.
Second reader: A finer uniformity on the target gives a finer uniformity of uniform convergence. Ordinary monotonicity lemma.
The theorem `UniformFun.mono`.

```
(A : Type u_1) (B : Type u_3)
  ⊢ Monotone (@UniformFun.uniformSpace A B)
```

**28.** Grades 0 and 0. The shortest.
First reader: Two elements of one option are equal, so one is reached from the other in no steps.
Second reader: Two results of the same deterministic step reach each other. They are equal, so this is reflexivity in disguise.
From `StateTransition.reaches₁_fwd` and `StateTransition.Reaches₀.tail'` and `StateTransition.Reaches₀.refl`. Gone: `StateTransition.Reaches₀`, `StateTransition.Reaches₁`.

```
(A : Type u_1) (x1 : A → Option A) (x2 : A) (x3 : A) (x4 : A) (h1 : x4 ∈ x1 x2) (h2 : x3 ∈ x1 x2)
  ⊢ StateTransition.Reaches x1 x3 x4
```

**29.** Grades 0 and 0. The shortest.
First reader: A map into a type with one element is constant; says nothing.
Second reader: Any function into a one-point type is constant on a set. Says nothing.
From `Function.IsConstOn.exists_eqOn_const` and `Function.IsConst.isConstOn` and `Function.IsConst.of_subsingleton_codomain`. Gone: `Function.IsConst`, `Function.IsConstOn`.

```
(A : Type u_1) (B : Type u_2) [Nonempty B] (x1 : A → B) (x2 : Set A) [Subsingleton B]
  ⊢ ∃ (b : B), Set.EqOn x1 (Function.const A b) x2
```

**30.** Grades 1 and 0. Random, from everything that passed.
First reader: In a balanced category a filtered generator detects isomorphisms; balance is probably not needed.
Second reader: A cardinal-filtered generator detects isomorphisms. Colimits of generators already give this; the balanced hypothesis is not needed.
From `CategoryTheory.ObjectProperty.IsSeparating.isDetecting` and `CategoryTheory.ObjectProperty.IsStrongGenerator.isSeparating` and `CategoryTheory.ObjectProperty.IsCardinalFilteredGenerator.isStrongGenerator`. Gone: `CategoryTheory.ObjectProperty.IsSeparating`, `CategoryTheory.ObjectProperty.IsStrongGenerator`.

```
(A : Type u_1) [CategoryTheory.Category.{u_2, u_1} A] (x1 : CategoryTheory.ObjectProperty A) [CategoryTheory.Balanced A] (x2 : Cardinal.{u_3}) [_root_.Fact x2.IsRegular] (h1 : x1.IsCardinalFilteredGenerator x2)
  ⊢ x1.IsDetecting
```

**31.** Grades 1 and 1. Random, notions with 5 to 59 mentions.
First reader: A covering space of a discrete space is discrete, written with needless images and preimages.
Second reader: If the image of a covering map is discrete, so is the total space. Real content, awkwardly written with a preimage of everything.
From `IsLocalHomeomorphOn.isDiscrete_of_image` and `IsCoveringMapOn.isLocalHomeomorphOn` and `IsCoveringMap.isCoveringMapOn`. Gone: `IsLocalHomeomorphOn`, `IsCoveringMapOn`.

```
(A : Type u_1) (B : Type u_2) [TopologicalSpace A] [TopologicalSpace B] (x1 : A → B) (h1 : IsCoveringMap x1) (h2 : IsDiscrete (x1 '' x1 ⁻¹' Set.univ))
  ⊢ IsDiscrete (x1 ⁻¹' Set.univ)
```

**32.** Grades 0 and 0. Random, notions with 5 to 59 mentions.
First reader: The hypothesis that there are finitely many computations fails for every nonempty type.
Second reader: A bounds the size of its computations when these are finite. Computations are infinite unless A is empty, so nearly vacuous.
From `Fintype.card_le_card_of_rightTotal_unique` and `Relator.LeftUnique.flip` and `Computation.Mem.left_unique`. Gone: `Relator.LeftUnique`, `Relator.RightUnique`.

```
(A : Type u_1) [Fintype (Computation A)] [Fintype A] (h1 : Relator.RightTotal (flip fun (x1 : A) (x2 : Computation A) => x1 ∈ x2))
  ⊢ Fintype.card A ≤ Fintype.card (Computation A)
```

**33.** Grades 1 and 1. Random, notions with 5 to 59 mentions.
First reader: The codes of a countable coded type are recursively enumerable; ordinary.
Second reader: The set of codes of an encodable type is recursively enumerable. Ordinary computability lemma.
From `ComputablePred.to_re` and `PrimrecPred.computablePred` and `Primcodable.mem_range_encode`. Gone: `ComputablePred`, `PrimrecPred`.

```
(A : Type u_1) [Primcodable A]
  ⊢ REPred fun (n : ℕ) => n ∈ Set.range Encodable.encode
```

**34.** Grades 1 and 1. Mathlib, with a description.
First reader: Adding a meromorphic function does not change whether a function is meromorphic; ordinary.
Second reader: Adding a meromorphic function does not change whether a function is meromorphic at a point. Ordinary lemma.
The theorem `MeromorphicAt.meromorphicAt_add_iff_meromorphicAt₂`.

```
(A : Type u_1) [NontriviallyNormedField A] (B : Type u_3) [NormedAddCommGroup B] [NormedSpace A B] (x1 : A) (x2 : A → B) (x3 : A → B) (h1 : MeromorphicAt x3 x1)
  ⊢ MeromorphicAt (x2 + x3) x1 ↔ MeromorphicAt x2 x1
```

**35.** Grades 1 and 1. The shortest.
First reader: A nonzero power map on the circle is locally injective; ordinary.
Second reader: The nonzero integer power map on the circle is locally injective. Fine, but a weak form of being a covering.
From `IsLocalHomeomorph.isLocallyInjective` and `IsQuotientCoveringMap.isLocalHomeomorph` and `Circle.isQuotientCoveringMap_zpow`. Gone: `IsLocalHomeomorph`, `IsQuotientCoveringMap`.

```
(x1 : ℤ) [NeZero x1]
  ⊢ IsLocallyInjective fun (x : Circle) => x ^ x1
```

**36.** Grades 1 and 1. Mathlib, with a description.
First reader: Nowhere dense sets are meagre; immediate but used.
Second reader: Nowhere dense sets are meagre. Immediate, ordinary lemma connecting two notions.
The theorem `IsNowhereDense.isMeagre`.

```
(A : Type u_1) [TopologicalSpace A] (x1 : Set A) (h1 : IsNowhereDense x1)
  ⊢ IsMeagre x1
```

**37.** Grades 2 and 2. Mathlib, with a description.
First reader: For every binary operation on ordinals, the ordinals closed under it are unbounded; clean and general.
Second reader: For any binary operation on ordinals, the ordinals closed under it are unbounded. Clean general statement worth a number in a textbook.
The theorem `Ordinal.isCofinal_setOfPred_isPrincipal`.

```
(x1 : Ordinal.{u_1} → Ordinal.{u_1} → Ordinal.{u_1})
  ⊢ IsCofinal {o : Ordinal.{u_1} | Ordinal.IsPrincipal x1 o}
```

**38.** Grades 1 and 1. The shortest.
First reader: An element that commutes with all others can be cancelled on the left if on the right; ordinary.
Second reader: Where right cancellation holds, a central element can be cancelled on the left. Ordinary lemma in unusual notation.
From `IsAddRightRegular.left_of_addCommute` and `IsVAddRegular.isAddRightRegular` and `IsVAddRegular.all`. Gone: `IsVAddRegular`, `IsAddRightRegular`.

```
(A : Type u_1) [Add A] [IsLeftCancelVAdd Aᵃᵒᵖ A] (x1 : A) (h1 : ∀ (b : A), AddCommute x1 b)
  ⊢ IsAddLeftRegular x1
```

**39.** Grades 0 and 1. Random, notions with 5 to 59 mentions.
First reader: A one-term sequence bound to a function terminates when the value does; bookkeeping.
Second reader: Binding a one-element weak sequence terminates exactly when the function's value does. Piece of a monad law; ordinary helper.
From `Computation.terminates_of_liftRel` and `Stream'.WSeq.destruct_congr` and `Stream'.WSeq.ret_bind`. Gone: `Computation.LiftRel`, `Stream'.WSeq.Equiv`.

```
(A : Type u_1) (B : Type u_2) (x1 : B) (x2 : B → Stream'.WSeq A)
  ⊢ ((Stream'.WSeq.ret x1).bind x2).destruct.Terminates ↔ (x2 x1).destruct.Terminates
```

**40.** Grades 1 and 1. Random, notions with 5 to 59 mentions.
First reader: The negative of a lower semicontinuous function is upper semicontinuous, in an odd notation.
Second reader: The negative of a lower semicontinuous function is upper semicontinuous, stated at a point within a set in unfolded form.
From `SemicontinuousAt.semicontinuousWithinAt` and `LowerSemicontinuousAt.neg` and `Semicontinuous.semicontinuousAt`. Gone: `SemicontinuousAt`, `LowerSemicontinuousAt`.

```
(A : Type u_1) (B : Type u_2) [TopologicalSpace A] [PartialOrder B] [AddCommGroup B] (x1 : A → B) (x2 : A) (x3 : Set A) [IsOrderedAddMonoid B] (h1 : Semicontinuous fun (x1_1 : A) (x2 : B) => x1 x1_1 > x2)
  ⊢ SemicontinuousWithinAt (fun (x1_1 : A) (x2 : B) => x2 > (-x1) x1_1) x3 x2
```

**41.** Grades 1 and 1. Random, notions with 5 to 59 mentions.
First reader: A chosen inverse is a left inverse on a set where the map is injective; ordinary, heavy hypotheses.
Second reader: Under injectivity and mapping conditions, the chosen inverse undoes the function at a point. Ordinary helper about partial inverses.
From `Set.RightInvOn.eq` and `Set.InjOn.rightInvOn_of_leftInvOn` and `Set.SurjOn.rightInvOn_invFunOn`. Gone: `Set.LeftInvOn`, `Set.RightInvOn`.

```
(A : Type u_1) (B : Type u_2) [Nonempty A] (x1 : Set A) (x2 : A → B) (x3 : Set A) (x4 : Set B) (h1 : Set.InjOn x2 x1) (h2 : Set.SurjOn x2 x3 x4) (h3 : Set.MapsTo x2 x1 x4) (h4 : Set.MapsTo (Function.invFunOn x2 x3) x4 x1) (x5 : A) (h5 : x5 ∈ x1)
  ⊢ Function.invFunOn x2 x3 (x2 x5) = x5
```

**42.** Grades 1 and 1. The shortest.
First reader: A member of a uniformly equicontinuous family is continuous on a set; ordinary.
Second reader: Each member of a uniformly equicontinuous family is continuous on any set. Ordinary, much weakened consequence.
From `EquicontinuousOn.continuousOn` and `Equicontinuous.equicontinuousOn` and `UniformEquicontinuous.equicontinuous`. Gone: `EquicontinuousOn`, `Equicontinuous`.

```
(A : Type u_1) (B : Type u_2) (C : Type u_3) [UniformSpace B] [UniformSpace C] (x1 : A → C → B) (x2 : Set C) (h1 : UniformEquicontinuous x1) (x3 : A)
  ⊢ ContinuousOn (x1 x3) x2
```

**43.** Grades 0 and 0. The shortest.
First reader: An empty matrix is non-degenerate; says nothing.
Second reader: The empty square matrix is separating on the left. Vacuous.
From `Matrix.Nondegenerate.separatingLeft` and `Matrix.Nonsingular.nondegenerate` and `Matrix.Nonsingular.of_isEmpty`. Gone: `Matrix.Nonsingular`, `Matrix.Nondegenerate`.

```
(A : Type u_1) (B : Type u_2) [Fintype A] [CommRing B] [DecidableEq A] [IsEmpty A] (x1 : Matrix A A B)
  ⊢ x1.SeparatingLeft
```

**44.** Grades 1 and 1. The shortest.
First reader: Every element of an ordinal is a subset of it; ordinary.
Second reader: A von Neumann ordinal is contained in its power set. Transitivity of ordinals reworded; ordinary.
From `ZFSet.IsTransitive.subset_powerset` and `ZFSet.IsOrdinal.isTransitive` and `ZFSet.isOrdinal_toZFSet`. Gone: `ZFSet.IsOrdinal`, `ZFSet.IsTransitive`.

```
(x1 : Ordinal.{u_1})
  ⊢ x1.toZFSet ⊆ x1.toZFSet.powerset
```

**45.** Grades 1 and 1. The shortest.
First reader: Finite sets can be amalgamated; ordinary example.
Second reader: Finite sets, in the empty language, have the amalgamation property. Ordinary step towards their being a Fraïssé class.
From `FirstOrder.Language.IsUltrahomogeneous.amalgamation_age` and `FirstOrder.Language.IsFraisseLimit.ultrahomogeneous` and `FirstOrder.Language.empty.isFraisseLimit_of_countable_infinite`. Gone: `FirstOrder.Language.IsFraisseLimit`, `FirstOrder.Language.IsUltrahomogeneous`.

```
(A : Type u_1) [Countable A] [Infinite A] [FirstOrder.Language.empty.Structure A]
  ⊢ FirstOrder.Language.Amalgamation (FirstOrder.Language.empty.age A)
```

**46.** Grades 1 and 1. The shortest.
First reader: Leaving out the loops does not change the rank of a matroid, written through the dual; ordinary.
Second reader: Removing the coloops of the dual, that is the loops, keeps the rank of a matroid. Ordinary lemma.
From `Matroid.Spanning.eRk_eq` and `Matroid.Coindep.compl_spanning` and `Matroid.coloops_indep`. Gone: `Matroid.Coindep`, `Matroid.Spanning`.

```
(A : Type u_1) (x1 : Matroid A)
  ⊢ x1.eRk (x1.E \ x1✶.coloops) = x1.eRank
```

**47.** Grades 0 and 0. Random, notions with 5 to 59 mentions.
First reader: A set that contains the ground set minus nothing has full closure; disguise.
Second reader: A set containing the ground set minus nothing has closure the ground set. Trivial, with an empty set written in.
From `Matroid.Spanning.closure_eq_of_superset` and `Matroid.Coindep.compl_spanning` and `Matroid.empty_indep`. Gone: `Matroid.Spanning`, `Matroid.Coindep`.

```
(A : Type u_1) (x1 : Matroid A) (x2 : Set A) (h1 : x1.E \ ∅ ⊆ x2)
  ⊢ x1.closure x2 = x1.E
```

**48.** Grades 1 and 1. Random, notions with 5 to 59 mentions.
First reader: A uniformly convergent series converges locally uniformly along its partial sums; ordinary.
Second reader: Partial sums of a uniformly convergent series converge locally uniformly on any set. Ordinary weakening for later use.
From `TendstoLocallyUniformly.tendstoLocallyUniformlyOn` and `HasSumLocallyUniformly.tendstoLocallyUniformly_finsetRange` and `HasSumUniformly.hasSumLocallyUniformly`. Gone: `TendstoLocallyUniformly`, `HasSumLocallyUniformly`.

```
(A : Type u_1) (B : Type u_2) [AddCommMonoid A] [UniformSpace A] [TopologicalSpace B] (x1 : ℕ → B → A) (x2 : B → A) (x3 : Set B) (h1 : HasSumUniformly x1 x2)
  ⊢ TendstoLocallyUniformlyOn (fun (x1_1 : ℕ) (x2 : B) => ∑ i ∈ Finset.range x1_1, x1 i x2) x2 Filter.atTop x3
```

**49.** Grades 1 and 1. Random, notions with 5 to 59 mentions.
First reader: Any two models of a maximal theory have the same complete theory; ordinary.
Second reader: Two models of a maximal theory have the same complete theory. Close to the definition, but a usable lemma.
From `FirstOrder.Language.ElementarilyEquivalent.completeTheory_eq` and `FirstOrder.Language.Theory.IsComplete.models_elementarily_equivalent` and `FirstOrder.Language.Theory.IsMaximal.isComplete`. Gone: `FirstOrder.Language.ElementarilyEquivalent`, `FirstOrder.Language.Theory.IsComplete`.

```
(A : Type u_1) (B : Type u_2) [Nonempty A] [Nonempty B] (x1 : FirstOrder.Language) [x1.Structure A] [x1.Structure B] (x2 : x1.Theory) (h1 : x2.IsMaximal) [A ⊨ x2] [B ⊨ x2]
  ⊢ x1.completeTheory A = x1.completeTheory B
```

**50.** Grades 0 and 1. The shortest.
First reader: The graph of the identity is definable; says nothing.
Second reader: The graph of the identity function is definable. Very small, awkwardly written, but a usable step.
From `Set.TermDefinable.definable_tupleGraph` and `Set.TermDefinable₁.termDefinable` and `Set.TermDefinable₁.id`. Gone: `Set.TermDefinable₁`, `Set.TermDefinable`.

```
(A : Type u_1) (x1 : Set A) (x2 : FirstOrder.Language) [x2.Structure A]
  ⊢ x1.Definable x2 (Function.tupleGraph fun (v : Unit → A) => id (v ()))
```

**51.** Grades 1 and 1. Mathlib, with a description.
First reader: Every row of an irreducible matrix has a positive entry; ordinary.
Second reader: Every row of an irreducible matrix with at least two indices has a positive entry. Ordinary preliminary to Perron–Frobenius.
The theorem `Matrix.IsIrreducible.exists_pos`.

```
(A : Type u_1) (B : Type u_2) [Ring B] [LinearOrder B] (x1 : Matrix A A B) [Nontrivial A] (h1 : x1.IsIrreducible) (x2 : A)
  ⊢ ∃ (j : A), 0 < x1 x2 j
```

**52.** Grades 1 and 0. Random, notions with 5 to 59 mentions.
First reader: The objects of a dense functor detect isomorphisms; balance is probably not needed.
Second reader: The objects of a dense functor detect isomorphisms. True in every category, so the balanced hypothesis is not needed.
From `CategoryTheory.ObjectProperty.IsSeparating.isDetecting` and `CategoryTheory.ObjectProperty.IsStrongGenerator.isSeparating` and `CategoryTheory.Functor.isStrongGenerator_of_isDense`. Gone: `CategoryTheory.ObjectProperty.IsSeparating`, `CategoryTheory.ObjectProperty.IsStrongGenerator`.

```
(A : Type u_1) [CategoryTheory.Category.{u_2, u_1} A] [CategoryTheory.Balanced A] (B : Type u_3) [CategoryTheory.Category.{u_4, u_3} B] (x1 : CategoryTheory.Functor B A) [x1.IsDense]
  ⊢ (CategoryTheory.ObjectProperty.ofObj x1.obj).IsDetecting
```

**53.** Grades 0 and 0. The shortest.
First reader: A Scott open set is inaccessible by directed suprema; that is nearly the definition.
Second reader: A Scott open set is inaccessible by directed suprema. Definition of the topology restricted to a family; same as number 7.
From `DirSupInacc.dirSupInaccOn` and `DirSupInacc.of_compl` and `Topology.IsScott.dirSupClosed_of_isClosed`. Gone: `DirSupClosed`, `DirSupInacc`.

```
(A : Type u_1) [Preorder A] [TopologicalSpace A] [Topology.IsScott A Set.univ] (x1 : Set A) (x2 : Set (Set A)) [IsClosed x1ᶜ]
  ⊢ DirSupInaccOn x2 x1
```

**54.** Grades 1 and 1. The shortest.
First reader: A ring is standard smooth over itself; a check of the definition.
Second reader: A ring is standard smooth over itself. Ordinary base case.
From `RingHom.IsStandardSmooth.toAlgebra` and `RingHom.IsStandardSmoothOfRelativeDimension.isStandardSmooth` and `RingHom.IsStandardSmoothOfRelativeDimension.id`. Gone: `RingHom.IsStandardSmoothOfRelativeDimension`, `RingHom.IsStandardSmooth`.

```
(A : Type u_1) [CommRing A]
  ⊢ Algebra.IsStandardSmooth A A
```

**55.** Grades 2 and 3. Mathlib, with a description.
First reader: A sigma-algebra generated by s has at most max(card s, 2) to the power aleph-zero sets; numbered textbook theorem.
Second reader: The sigma-algebra generated by a family has at most max(size, 2) to the aleph-zero members. Sharp, general, with striking consequences.
The theorem `MeasurableSpace.cardinal_generateMeasurable_le`.

```
(A : Type u) (x1 : Set (Set A))
  ⊢ Cardinal.mk ↑{t : Set A | MeasurableSpace.GenerateMeasurable x1 t} ≤ max (Cardinal.mk ↑x1) 2 ^ Cardinal.aleph0
```

**56.** Grades 1 and 0. Random, notions with 5 to 59 mentions.
First reader: A set whose elements are pairwise adjacent gives a complete subgraph; ordinary.
Second reader: A set whose points are pairwise adjacent yields a complete subgraph. The intermediate relation is padding around the meaning of clique.
From `SimpleGraph.IsIndContained.isContained` and `SimpleGraph.IsClique.top_isIndContained` and `Set.Pairwise.imp`. Gone: `SimpleGraph.IsIndContained`, `SimpleGraph.IsClique`.

```
(A : Type u_1) (x1 : Set A) (x2 : SimpleGraph A) (x3 : A → A → Prop) (h1 : x1.Pairwise x3) (h2 : ∀ ⦃a b : A⦄, x3 a b → x2.Adj a b)
  ⊢ (SimpleGraph.completeGraph ↑x1).IsContained x2
```

**57.** Grades 0 and 0. Random, notions with 5 to 59 mentions.
First reader: The index type is empty and yet has an element; never holds.
Second reader: Composition preserves uniform convergence for a family indexed by an empty type, with an index given. The hypotheses contradict each other.
From `UniformContinuousOn.comp_tendstoUniformly_eventually` and `UniformEquicontinuousOn.uniformContinuousOn` and `uniformEquicontinuousOn_empty`. Gone: `UniformEquicontinuousOn`, `UniformContinuousOn`.

```
(A : Type u_1) (B : Type u_2) (C : Type u_3) [UniformSpace B] [UniformSpace C] [IsEmpty A] (D : Type u_4) (E : Type u_5) (x1 : Filter E) (x2 : Set C) (x3 : E → D → C) (x4 : D → C) (x5 : A → C → B) (x6 : A) (h1 : ∀ᶠ (i : E) in x1, ∀ (x : D), x3 i x ∈ x2) (h2 : ∀ (x : D), x4 x ∈ x2) (h3 : TendstoUniformly x3 x4 x1)
  ⊢ TendstoUniformly (fun (i : E) (x : D) => x5 x6 (x3 i x)) (fun (x : D) => x5 x6 (x4 x)) x1
```

**58.** Grades 1 and 1. Random, notions with 5 to 59 mentions.
First reader: A locally uniform infinite product converges uniformly on compact sets along partial products; ordinary.
Second reader: Partial products of a locally uniformly convergent product converge uniformly on compact sets. Useful, ordinary transfer lemma.
From `HasProdUniformlyOn.tendstoUniformlyOn_finsetRange` and `HasProdLocallyUniformlyOn.hasProdUniformlyOn_of_isCompact` and `HasProdLocallyUniformly.hasProdLocallyUniformlyOn`. Gone: `HasProdLocallyUniformlyOn`, `HasProdUniformlyOn`.

```
(A : Type u_1) (B : Type u_2) [CommMonoid A] [UniformSpace A] (x1 : B → A) (x2 : Set B) (x3 : ℕ → B → A) [TopologicalSpace B] (h1 : HasProdLocallyUniformly x3 x1) (h2 : IsCompact x2)
  ⊢ TendstoUniformlyOn (fun (x1 : ℕ) (x2 : B) => ∏ i ∈ Finset.range x1, x3 i x2) x1 Filter.atTop x2
```

**59.** Grades 0 and 0. Random, notions with 5 to 59 mentions.
First reader: One iterate is bijective on fixed points if another is; the hypothesis always holds.
Second reader: One iterate is bijective on fixed points of a composite if the other is. Both always are; hypothesis not needed.
From `Set.BijOn.symm` and `Function.Commute.invOn_fixedPoints_comp` and `Function.Commute.iterate_iterate_self`. Gone: `Function.Commute`, `Set.InvOn`.

```
(A : Type u_1) (x1 : A → A) (x2 : ℕ) (x3 : ℕ) (h1 : Set.BijOn x1^[x2] (Function.fixedPoints (x1^[x2] ∘ x1^[x3])) (Function.fixedPoints (x1^[x2] ∘ x1^[x3])))
  ⊢ Set.BijOn x1^[x3] (Function.fixedPoints (x1^[x2] ∘ x1^[x3])) (Function.fixedPoints (x1^[x2] ∘ x1^[x3]))
```

**60.** Grades 1 and 2. The shortest.
First reader: A correspondence with open graph is lower hemicontinuous; useful, short.
Second reader: A correspondence with open graph is lower hemicontinuous at every point. Clean standard proposition on set-valued maps.
From `LowerHemicontinuous.lowerHemicontinuousAt` and `HasOpenLowerSections.lowerHemicontinuous` and `HasOpenCGraph.hasOpenLowerSections`. Gone: `LowerHemicontinuous`, `HasOpenLowerSections`.

```
(A : Type u_1) (B : Type u_2) [TopologicalSpace A] [TopologicalSpace B] (x1 : A → Set B) (h1 : HasOpenCGraph x1) (x2 : A)
  ⊢ LowerHemicontinuousAt x1 x2
```

**61.** Grades 0 and 1. Random, notions with 5 to 59 mentions.
First reader: Two points of one path component can be joined; the definition.
Second reader: Two points in the same path component are joined by a path. Ordinary symmetry and transitivity.
From `JoinedIn.joined` and `IsPathConnected.joinedIn` and `isPathConnected_pathComponent`. Gone: `JoinedIn`, `IsPathConnected`.

```
(A : Type u_1) [TopologicalSpace A] (x1 : A) (x2 : A) (x3 : A) (h1 : x1 ∈ pathComponent x3) (h2 : x2 ∈ pathComponent x3)
  ⊢ Joined x1 x2
```

**62.** Grades 0 and 0. Random, notions with 5 to 59 mentions.
First reader: A covering map for a group is continuous on a set; much weaker than its hypothesis.
Second reader: A quotient covering map is continuous on any set. Continuity is part of the notion, and the set adds nothing.
From `IsLocalHomeomorphOn.continuousOn` and `IsLocalHomeomorph.isLocalHomeomorphOn` and `IsQuotientCoveringMap.isLocalHomeomorph`. Gone: `IsLocalHomeomorphOn`, `IsLocalHomeomorph`.

```
(A : Type u_1) (B : Type u_2) [TopologicalSpace A] [TopologicalSpace B] (C : Type u_3) [Group C] [MulAction C A] (x1 : A → B) (x2 : Set A) (h1 : IsQuotientCoveringMap x1 C)
  ⊢ ContinuousOn x1 x2
```

**63.** Grades 0 and 0. The shortest.
First reader: A graph with one vertex is bipartite; says nothing.
Second reader: A graph with exactly one vertex is bipartite. Trivial, and nonemptiness is not needed.
From `SimpleGraph.IsBipartite.exists_isBipartiteWith` and `SimpleGraph.IsTree.isBipartite` and `SimpleGraph.IsTree.of_subsingleton`. Gone: `SimpleGraph.IsTree`, `SimpleGraph.IsBipartite`.

```
(A : Type u_1) (x1 : SimpleGraph A) [Nonempty A] [Subsingleton A]
  ⊢ ∃ (s : Set A) (t : Set A), x1.IsBipartiteWith s t
```

**64.** Grades 0 and 0. Random, notions with 5 to 59 mentions.
First reader: Permutations are respected by a relation on lists of options; only about how things are written.
Second reader: Permuted lists of options holding values give permuted lists of values. Relation-lifting jargon for removing a wrapper.
From `List.rel_perm_imp` and `Relator.LeftUnique.flip` and `Option.Mem.leftUnique`. Gone: `Relator.LeftUnique`, `Relator.RightUnique`.

```
(A : Type u_1)
  ⊢ Relator.LiftFun (List.Forall₂ (flip fun (x1 : A) (x2 : Option A) => x1 ∈ x2))
  (Relator.LiftFun (List.Forall₂ (flip fun (x1 : A) (x2 : Option A) => x1 ∈ x2)) fun (x1 x2 : Prop) => x1 → x2)
  List.Perm List.Perm
```

**65.** Grades 0 and 0. Random, notions with 5 to 59 mentions.
First reader: All values lie in an interval with one point, so everything is constant.
Second reader: Any function preserves uniform convergence of functions with values in a one-point interval. All functions are the same constant.
From `UniformContinuousOn.comp_tendstoUniformly` and `AbsolutelyContinuousOnInterval.uniformContinuousOn` and `AbsolutelyContinuousOnInterval.refl`. Gone: `AbsolutelyContinuousOnInterval`, `UniformContinuousOn`.

```
(A : Type u_1) [SeminormedAddCommGroup A] (B : Type u_2) (C : Type u_3) (x1 : Filter C) (x2 : ℝ) (x3 : C → B → ℝ) (x4 : B → ℝ) (x5 : ℝ → A) (h1 : ∀ (i : C) (x : B), x3 i x ∈ Set.uIcc x2 x2) (h2 : ∀ (x : B), x4 x ∈ Set.uIcc x2 x2) (h3 : TendstoUniformly x3 x4 x1)
  ⊢ TendstoUniformly (fun (i : C) (x : B) => x5 (x3 i x)) (fun (x : B) => x5 (x4 x)) x1
```

**66.** Grades 1 and 1. Mathlib, with a description.
First reader: Scalars of an algebra commute with multiplication; ordinary.
Second reader: In an algebra, scalars commute with left multiplication. Ordinary structural fact.
The theorem `Algebra.to_smulCommClass`.

```
(A : Type u_4) (B : Type u_5) [CommSemiring A] [Semiring B] [Algebra A B]
  ⊢ SMulCommClass A B B
```

**67.** Grades 0 and 0. The shortest.
First reader: A graph with one vertex is bipartite; says nothing.
Second reader: A graph with exactly one vertex is bipartite. Trivial, nonemptiness is not needed; same as number 63.
From `SimpleGraph.IsBipartite.exists_isBipartiteWith` and `SimpleGraph.IsTree.isBipartite` and `SimpleGraph.IsTree.of_subsingleton`. Gone: `SimpleGraph.IsTree`, `SimpleGraph.IsBipartite`.

```
(A : Type u_1) [Nonempty A] [Subsingleton A] (x1 : SimpleGraph A)
  ⊢ ∃ (s : Set A) (t : Set A), x1.IsBipartiteWith s t
```

**68.** Grades 1 and 1. Random, notions with 5 to 59 mentions.
First reader: For a closed inducing map the closure of an image point comes from the closure of the point; ordinary.
Second reader: For an inducing map with closed range, the closure of an image point lies in the image of the point's closure. Ordinary.
From `SpecializingMap.closure_singleton_subset` and `Topology.IsInducing.specializingMap` and `IsClosed.stableUnderSpecialization`. Gone: `StableUnderSpecialization`, `SpecializingMap`.

```
(A : Type u_1) [TopologicalSpace A] (B : Type u_2) [TopologicalSpace B] (x1 : B → A) (h1 : Topology.IsInducing x1) [IsClosed (Set.range x1)] (x2 : B)
  ⊢ closure {x1 x2} ⊆ x1 '' closure {x2}
```

**69.** Grades 1 and 1. Mathlib, with a description.
First reader: Integer powers are measurable in a measurable group; ordinary.
Second reader: Measurable multiplication and inversion make integer powers jointly measurable. Ordinary closure lemma.
The theorem `DivInvMonoid.measurableZPow`.

```
(A : Type u) [DivInvMonoid A] [MeasurableSpace A] [MeasurableMul₂ A] [MeasurableInv A]
  ⊢ MeasurablePow A ℤ
```

**70.** Grades 0 and 0. Random, notions with 5 to 59 mentions.
First reader: Every correspondence between discrete spaces has open lower sections; says nothing.
Second reader: If the product is discrete, a correspondence has open lower sections. Every set is open, so nothing is said.
From `HasOpenLowerSections.hasOpenLowerSectionsOn` and `HasOpenCGraph.hasOpenLowerSections` and `isOpen_discrete`. Gone: `HasOpenCGraph`, `HasOpenLowerSections`.

```
(A : Type u_1) (B : Type u_2) [TopologicalSpace A] [TopologicalSpace B] [DiscreteTopology (A × B)] (x1 : A → Set B) (x2 : Set A)
  ⊢ HasOpenLowerSectionsOn x1 x2
```

**71.** Grades 0 and 0. The shortest.
First reader: Two points of a simply connected set can be joined; the hypothesis is much stronger than needed.
Second reader: Two points of a simply connected set are joined. Only path connectedness is used, whose definition this is.
From `JoinedIn.joined` and `IsPathConnected.joinedIn` and `IsSimplyConnected.isPathConnected`. Gone: `JoinedIn`, `IsPathConnected`.

```
(A : Type u_1) [TopologicalSpace A] (x1 : A) (x2 : A) (x3 : Set A) (h1 : IsSimplyConnected x3) (h2 : x1 ∈ x3) (h3 : x2 ∈ x3)
  ⊢ Joined x1 x2
```

**72.** Grades 1 and 1. The shortest.
First reader: The subgraph of a walk is connected; ordinary.
Second reader: The subgraph traced by a walk is connected. Ordinary graph lemma.
From `SimpleGraph.Subgraph.Preconnected.coe` and `SimpleGraph.Subgraph.Connected.preconnected` and `SimpleGraph.Walk.toSubgraph_connected`. Gone: `SimpleGraph.Subgraph.Preconnected`, `SimpleGraph.Subgraph.Connected`.

```
(A : Type u_1) (x1 : SimpleGraph A) (x2 : A) (x3 : A) (x4 : x1.Walk x2 x3)
  ⊢ x4.toSubgraph.coe.Preconnected
```

**73.** Grades 0 and 0. The shortest.
First reader: No clique of size n gives none of larger size, only for star graphs and with odd arithmetic.
Second reader: If a star graph has no clique of one size, it has none larger. True for all graphs; star is irrelevant.
From `SimpleGraph.Colorable.cliqueFree` and `SimpleGraph.IsCompleteMultipartite.colorable_of_cliqueFree` and `SimpleGraph.IsCompleteMultipartite.starGraph`. Gone: `SimpleGraph.IsCompleteMultipartite`, `SimpleGraph.Colorable`.

```
(A : Type u_1) (x1 : A) (x2 : ℕ) (x3 : ℕ) (h1 : (SimpleGraph.starGraph x1).CliqueFree x2) (h2 : x2 - 1 < x3)
  ⊢ (SimpleGraph.starGraph x1).CliqueFree x3
```

**74.** Grades 0 and 1. The shortest.
First reader: Taking the head of a list is recursive in any oracle; says nothing.
Second reader: Taking the head of a vector is recursive relative to any oracle. Small base case for relative computability.
From `Partrec.recursiveIn` and `Nat.Partrec'.to_part` and `Nat.Partrec'.head`. Gone: `Nat.Partrec'`, `Partrec`.

```
(x1 : ℕ) (x2 : Set (ℕ →. ℕ))
  ⊢ RecursiveIn x2 ↑List.Vector.head
```

**75.** Grades 0 and 1. Random, notions with 5 to 59 mentions.
First reader: Associativity of bind, only for termination; bookkeeping.
Second reader: Termination of iterated binds of weak sequences does not depend on bracketing. Piece of associativity; ordinary helper.
From `Computation.terminates_of_liftRel` and `Stream'.WSeq.destruct_congr` and `Stream'.WSeq.bind_assoc_comp`. Gone: `Computation.LiftRel`, `Stream'.WSeq.Equiv`.

```
(A : Type u_1) (B : Type u_2) (C : Type u_3) (x1 : Stream'.WSeq C) (x2 : C → Stream'.WSeq B) (x3 : B → Stream'.WSeq A)
  ⊢ ((x1.bind x2).bind x3).destruct.Terminates ↔
  (x1.bind ((fun (y : Stream'.WSeq B) => y.bind x3) ∘ x2)).destruct.Terminates
```

**76.** Grades 1 and 1. Random, notions with 5 to 59 mentions.
First reader: One-one reducibility does not change under a computable renaming; ordinary.
Second reader: One-one reducibility of a predicate is unchanged by a computable re-encoding of its domain. Ordinary invariance lemma.
From `OneOneEquiv.le_congr_left` and `OneOneEquiv.of_equiv` and `Computable.equiv₂`. Gone: `OneOneEquiv`, `Equiv.Computable`.

```
(A : Type u_1) (B : Type u_2) [Denumerable A] [Denumerable B] (C : Type u_3) [Primcodable C] (x1 : B → Prop) (x2 : C → Prop)
  ⊢ (x1 ∘ ⇑(Denumerable.equiv₂ A B)) ≤₁ x2 ↔ x1 ≤₁ x2
```

**77.** Grades 1 and 1. The shortest.
First reader: The class of morphisms locally of finite type contains identities; ordinary.
Second reader: Identity morphisms of schemes are locally of finite type, phrased through an associated ring property. Ordinary.
From `AlgebraicGeometry.HasRingHomProperty.containsIdentities` and `RingHom.HoldsForLocalizationAway.containsIdentities` and `RingHom.finiteType_holdsForLocalizationAway`. Gone: `RingHom.HoldsForLocalizationAway`, `RingHom.ContainsIdentities`.

```
(x1 : CategoryTheory.MorphismProperty AlgebraicGeometry.Scheme) [AlgebraicGeometry.HasRingHomProperty x1 @RingHom.FiniteType]
  ⊢ x1.ContainsIdentities
```

**78.** Grades 1 and 1. Mathlib, with a description.
First reader: Left cancellation passes to a subset closed under multiplication; ordinary.
Second reader: A subset closed under multiplication inherits left cancellation. Ordinary inheritance lemma.
The theorem `MulMemClass.isLeftCancelMul`.

```
(A : Type u_1) (B : Type u_3) [Mul A] [SetLike B A] [MulMemClass B A] [IsLeftCancelMul A] (x1 : B)
  ⊢ IsLeftCancelMul ↥x1
```

**79.** Grades 1 and 0. Random, from everything that passed.
First reader: A multiplicative map with connected range has a range with perfect closure; special case with a needless algebraic setting.
Second reader: Connected image of a zero-preserving monoid map has perfect closure. The map only supplies two points, disguising a general topological fact.
From `Preperfect.perfect_closure` and `IsPreconnected.preperfect_of_nontrivial` and `MonoidWithZeroHom.range_nontrivial`. Gone: `Preperfect`, `Set.Nontrivial`.

```
(A : Type u_1) (B : Type u_2) [MulZeroOneClass A] [MulZeroOneClass B] [Nontrivial B] [TopologicalSpace B] (x1 : A →*₀ B) [T1Space B] (h1 : IsPreconnected (Set.range ⇑x1))
  ⊢ Perfect (closure (Set.range ⇑x1))
```

**80.** Grades 1 and 1. Random, from everything that passed.
First reader: Iterates send points of a given period to such points; ordinary.
Second reader: Iterates of a map preserve its set of points of a given period. Ordinary dynamical lemma.
From `Function.Semiconj.mapsTo_ptsOfPeriod` and `Function.Commute.semiconj` and `Function.Commute.iterate_self`. Gone: `Function.Commute`, `Function.Semiconj`.

```
(A : Type u_1) (x1 : A → A) (x2 : ℕ) (x3 : ℕ)
  ⊢ Set.MapsTo x1^[x2] (Function.ptsOfPeriod x1 x3) (Function.ptsOfPeriod x1 x3)
```

**81.** Grades 1 and 1. Random, notions with 5 to 59 mentions.
First reader: A closed continuous map with finite image on an irreducible closed Jacobson set is constant; good, but with a needless closure.
Second reader: A closed continuous map with finite image on a closed irreducible Jacobson set is constant. Good content; the closure is redundant.
From `subsingleton_image_closure_of_finite_of_isPreirreducible` and `IsPreirreducible.of_subtype` and `IsClosed.isLocallyClosed`. Gone: `IsPreirreducible`, `IsLocallyClosed`.

```
(A : Type u_1) (B : Type u_2) [TopologicalSpace A] [TopologicalSpace B] [JacobsonSpace A] (x1 : A → B) (x2 : Set A) [IsClosed x2] [PreirreducibleSpace ↑x2] (h1 : Continuous x1) (h2 : IsClosedMap x1) (h3 : (x1 '' x2).Finite)
  ⊢ (x1 '' closure x2).Subsingleton
```

**82.** Grades 1 and 1. The shortest.
First reader: A balanced category with at most one arrow between objects is a groupoid; short and ordinary.
Second reader: A balanced category with at most one arrow between objects is a groupoid. Short, ordinary observation.
From `CategoryTheory.ObjectProperty.isGroupoid_of_isCodetecting_bot` and `CategoryTheory.ObjectProperty.IsCoseparating.isCodetecting` and `CategoryTheory.ObjectProperty.isCoseparating_bot_of_isThin`. Gone: `CategoryTheory.ObjectProperty.IsCoseparating`, `CategoryTheory.ObjectProperty.IsCodetecting`.

```
(A : Type u_1) [CategoryTheory.Category.{u_2, u_1} A] [CategoryTheory.Balanced A] [Quiver.IsThin A]
  ⊢ CategoryTheory.IsGroupoid A
```

**83.** Grades 1 and 1. The shortest.
First reader: The class of morphisms locally of finite presentation contains identities; ordinary.
Second reader: Identity morphisms of schemes are locally of finite presentation, phrased through an associated ring property. Ordinary.
From `AlgebraicGeometry.HasRingHomProperty.containsIdentities` and `RingHom.HoldsForLocalizationAway.containsIdentities` and `RingHom.finitePresentation_holdsForLocalizationAway`. Gone: `RingHom.HoldsForLocalizationAway`, `RingHom.ContainsIdentities`.

```
(x1 : CategoryTheory.MorphismProperty AlgebraicGeometry.Scheme) [AlgebraicGeometry.HasRingHomProperty x1 @RingHom.FinitePresentation]
  ⊢ x1.ContainsIdentities
```

**84.** Grades 1 and 1. The shortest.
First reader: A rational distribution function made from a measurable function is monotone; ordinary.
Second reader: The rational distribution function built from a measurable family is monotone. Ordinary property of an auxiliary construction.
From `ProbabilityTheory.IsRatStieltjesPoint.mono` and `ProbabilityTheory.IsMeasurableRatCDF.isRatStieltjesPoint` and `ProbabilityTheory.isMeasurableRatCDF_toRatCDF`. Gone: `ProbabilityTheory.IsRatStieltjesPoint`, `ProbabilityTheory.IsMeasurableRatCDF`.

```
(A : Type u_1) [MeasurableSpace A] (x1 : A → ℚ → ℝ) (x2 : A) (h1 : Measurable x1)
  ⊢ Monotone (ProbabilityTheory.toRatCDF x1 x2)
```

**85.** Grades 0 and 0. Random, from everything that passed.
First reader: The reciprocals of conjugate exponents add up to one over one; only notation.
Second reader: Reciprocals of real Hölder conjugates add to one after coercion. Definition with casts.
From `Real.HolderTriple.one_div_add_one_div` and `NNReal.HolderTriple.coe` and `Real.HolderConjugate.toNNReal`. Gone: `NNReal.HolderTriple`, `Real.HolderTriple`.

```
(x1 : ℝ) (x2 : ℝ) (h1 : x1.HolderConjugate x2)
  ⊢ 1 / ↑x1.toNNReal + 1 / ↑x2.toNNReal = 1 / ↑1
```

**86.** Grades 1 and 1. Random, from everything that passed.
First reader: A computable predicate stays computable on codes; ordinary.
Second reader: A computable predicate on optional values gives a computable predicate on codes by decoding. Ordinary transfer lemma.
From `ComputablePred.computable_of_manyOneReducible` and `ManyOneReducible.mk` and `Computable.decode`. Gone: `ManyOneReducible`, `Computable`.

```
(A : Type u_1) [Primcodable A] (x1 : Option A → Prop) (h1 : ComputablePred x1)
  ⊢ ComputablePred fun (a : ℕ) => x1 (Encodable.decode a)
```

**87.** Grades 1 and 1. Random, notions with 5 to 59 mentions.
First reader: The strict part of a preorder on a finite type is well founded; ordinary.
Second reader: On a finite preordered type the strict part is well founded on every set. Same as number 26; reflexivity assumption redundant.
From `Set.PartiallyWellOrderedOn.wellFoundedOn` and `Set.partiallyWellOrderedOn_of_wellQuasiOrdered` and `Finite.wellQuasiOrdered`. Gone: `Set.PartiallyWellOrderedOn`, `WellQuasiOrdered`.

```
(A : Type u_1) (x1 : A → A → Prop) (x2 : Set A) [IsPreorder A x1] [Finite A] [Std.Refl x1]
  ⊢ x2.WellFoundedOn fun (a b : A) => x1 a b ∧ ¬x1 b a
```

**88.** Grades 1 and 1. The shortest.
First reader: The union of an ordinal is contained in it; ordinary.
Second reader: The union of a von Neumann ordinal is contained in it. Transitivity of ordinals reworded; ordinary.
From `ZFSet.IsTransitive.sUnion_subset` and `ZFSet.IsOrdinal.isTransitive` and `ZFSet.isOrdinal_toZFSet`. Gone: `ZFSet.IsOrdinal`, `ZFSet.IsTransitive`.

```
(x1 : Ordinal.{u_1})
  ⊢ x1.toZFSet.sUnion ⊆ x1.toZFSet
```

**89.** Grades 1 and 1. The shortest.
First reader: A generated algebra of sets is a semiring of sets; ordinary.
Second reader: The algebra of sets generated by a family is a semiring of sets. Ordinary link between two notions.
From `MeasureTheory.IsSetRing.isSetSemiring` and `MeasureTheory.IsSetAlgebra.isSetRing` and `MeasureTheory.isSetAlgebra_generateSetAlgebra`. Gone: `MeasureTheory.IsSetAlgebra`, `MeasureTheory.IsSetRing`.

```
(A : Type u_1) (x1 : Set (Set A))
  ⊢ MeasureTheory.IsSetSemiring (MeasureTheory.generateSetAlgebra x1)
```

**90.** Grades 0 and 0. Random, notions with 5 to 59 mentions.
First reader: Every set in a discrete space is open; says nothing.
Second reader: If the product is discrete, the points whose value contains a given element form an open set. Every set is open.
From `Semicontinuous.isOpen` and `HasOpenCGraph.hasOpenLowerSections` and `isOpen_discrete`. Gone: `Semicontinuous`, `HasOpenCGraph`.

```
(A : Type u_1) (B : Type u_2) [TopologicalSpace A] [TopologicalSpace B] (x1 : A → Set B) [DiscreteTopology (A × B)] (x2 : B)
  ⊢ IsOpen {x : A | x2 ∈ x1 x}
```

**91.** Grades 0 and 0. Random, notions with 5 to 59 mentions.
First reader: Adding zero is injective; says nothing.
Second reader: Adding zero is injective. Immediate from the zero law.
From `IsAddLeftRegular.isVAddRegular` and `IsAddRegular.left` and `isAddRegular_zero`. Gone: `IsAddLeftRegular`, `IsAddRegular`.

```
(A : Type u_1) [AddZeroClass A]
  ⊢ IsVAddRegular A 0
```

**92.** Grades 1 and 1. Mathlib, with a description.
First reader: A homomorphism sends elements with a left inverse to such elements; ordinary.
Second reader: A monoid homomorphism sends left-invertible elements to left-invertible elements. Ordinary lemma.
The theorem `MonoidHom.map_exists_left_inv`.

```
(A : Type u_4) (B : Type u_5) (C : Type u_9) [MulOne A] [MulOne B] [FunLike C A B] [MonoidHomClass C A B] (x1 : C) (x2 : A) (h1 : ∃ (y : A), y * x2 = 1)
  ⊢ ∃ (y : B), y * x1 x2 = 1
```

**93.** Grades 2 and 3. Random, from everything that passed.
First reader: The test of Los and Vaught: a categorical theory without finite models is complete; named theorem.
Second reader: Vaught's test: a theory without finite models, categorical in a large enough cardinal, has elementarily equivalent models. Powerful criterion for completeness.
From `FirstOrder.Language.ElementarilyEquivalent.completeTheory_eq` and `FirstOrder.Language.Theory.IsComplete.models_elementarily_equivalent` and `Cardinal.Categorical.isComplete`. Gone: `FirstOrder.Language.ElementarilyEquivalent`, `FirstOrder.Language.Theory.IsComplete`.

```
(A : Type u_1) (B : Type u_2) [Nonempty A] [Nonempty B] (x1 : FirstOrder.Language) [x1.Structure A] [x1.Structure B] (x2 : x1.Theory) (x3 : Cardinal.{u_5}) (h1 : x3.Categorical x2) (h2 : Cardinal.aleph0 ≤ x3) (h3 : Cardinal.lift.{u_5, max u_3 u_4} x1.card ≤ Cardinal.lift.{max u_3 u_4, u_5} x3) (h4 : x2.IsSatisfiable) [∀ (M : x2.ModelType), Infinite ↑M] [A ⊨ x2] [B ⊨ x2]
  ⊢ x1.completeTheory A = x1.completeTheory B
```

**94.** Grades 0 and 0. Random, from everything that passed.
First reader: The graph only serves to give two different points; a disguise of a fact on connected sets.
Second reader: The connected vertex set of a loopless graph with an edge has perfect closure. The graph only supplies two distinct points.
From `Preperfect.perfect_closure` and `IsPreconnected.preperfect_of_nontrivial` and `Graph.vertexSet_nontrivial_of_edgeSet_nonempty_of_loopless`. Gone: `Preperfect`, `Set.Nontrivial`.

```
(A : Type u_1) [TopologicalSpace A] [T1Space A] (B : Type u_2) (x1 : Graph A B) [x1.Loopless] (h1 : x1.edgeSet.Nonempty) (h2 : IsPreconnected x1.vertexSet)
  ⊢ Perfect (closure x1.vertexSet)
```

**95.** Grades 1 and 1. Random, from everything that passed.
First reader: A nondegenerate closed interval in a dense complete order is perfect; ordinary, needless closure.
Second reader: A nondegenerate closed interval in a dense complete order is perfect. Natural fact, but closure and T1 are redundant.
From `Preperfect.perfect_closure` and `IsPreconnected.preperfect_of_nontrivial` and `isPreconnected_uIcc`. Gone: `Preperfect`, `IsPreconnected`.

```
(A : Type u_1) [TopologicalSpace A] [T1Space A] [ConditionallyCompleteLinearOrder A] (x1 : A) (x2 : A) (h1 : (Set.uIcc x1 x2).Nontrivial) [OrderTopology A] [DenselyOrdered A]
  ⊢ Perfect (closure (Set.uIcc x1 x2))
```

**96.** Grades 1 and 1. The shortest.
First reader: A map into a type with one element is injective only on sets with at most one element; ordinary.
Second reader: A function to a one-point type is injective on a set exactly when the set has at most one point. Small, ordinary.
From `Function.IsConstOn.injOn_iff` and `Function.IsConst.isConstOn` and `Function.IsConst.of_subsingleton_codomain`. Gone: `Function.IsConst`, `Function.IsConstOn`.

```
(A : Type u_1) (B : Type u_2) (x1 : A → B) (x2 : Set A) [Subsingleton B]
  ⊢ Set.InjOn x1 x2 ↔ x2.Subsingleton
```

**97.** Grades 0 and 0. The shortest.
First reader: An empty matrix is non-degenerate; says nothing.
Second reader: The empty square matrix is separating on the right. Vacuous.
From `Matrix.Nondegenerate.separatingRight` and `Matrix.Nonsingular.nondegenerate` and `Matrix.Nonsingular.of_isEmpty`. Gone: `Matrix.Nonsingular`, `Matrix.Nondegenerate`.

```
(A : Type u_1) (B : Type u_2) [Fintype A] [CommRing B] [DecidableEq A] [IsEmpty A] (x1 : Matrix A A B)
  ⊢ x1.SeparatingRight
```

**98.** Grades 0 and 1. The shortest.
First reader: The order of the discriminant at infinity is not negative; much weaker than the known value.
Second reader: The modular discriminant has nonnegative order at infinity. Weak form of order one; exact value type of the order not known to me.
From `UpperHalfPlane.IsBoundedAtImInfty.orderAtInfty_nonneg` and `UpperHalfPlane.IsZeroAtImInfty.isBoundedAtImInfty` and `ModularForm.discriminant_isZeroAtImInfty`. Gone: `UpperHalfPlane.IsZeroAtImInfty`, `UpperHalfPlane.IsBoundedAtImInfty`.

```

  ⊢ 0 ≤ UpperHalfPlane.orderAtInfty ModularForm.discriminant
```

**99.** Grades 1 and 1. The shortest.
First reader: An irreducible component is connected; ordinary.
Second reader: Irreducible components are connected. Ordinary lemma.
From `IsPreirreducible.isPreconnected` and `IsIrreducible.isPreirreducible` and `isIrreducible_irreducibleComponent`. Gone: `IsIrreducible`, `IsPreirreducible`.

```
(A : Type u_1) [TopologicalSpace A] (x1 : A)
  ⊢ IsPreconnected (irreducibleComponent x1)
```

**100.** Grades 2 and 2. The shortest.
First reader: A groupoid with coequalizers has at most one arrow between any two objects; short, clean, slightly surprising.
Second reader: A groupoid with all coequalizers has at most one arrow between any two objects. Clean, slightly surprising, worth stating.
From `CategoryTheory.ObjectProperty.isThin_of_isCoseparating_bot` and `CategoryTheory.ObjectProperty.IsCodetecting.isCoseparating` and `CategoryTheory.ObjectProperty.isCodetecting_bot_of_isGroupoid`. Gone: `CategoryTheory.ObjectProperty.IsCodetecting`, `CategoryTheory.ObjectProperty.IsCoseparating`.

```
(A : Type u_1) [CategoryTheory.Category.{u_2, u_1} A] [CategoryTheory.Limits.HasCoequalizers A] [CategoryTheory.IsGroupoid A]
  ⊢ Quiver.IsThin A
```

**101.** Grades 1 and 0. Random, notions with 5 to 59 mentions.
First reader: A map is not open at a point where it is maximal; one of the two hypotheses is not needed.
Second reader: At a maximum on a set, a function is not locally open. Good fact, but the condition on smaller values is not needed.
From `IsLocalExtrOn.not_nhds_le_map` and `IsExtrOn.isLocalExtrOn` and `IsMaxOn.isExtr`. Gone: `IsExtrOn`, `IsLocalExtrOn`.

```
(A : Type u_1) (B : Type u_2) [TopologicalSpace A] [Preorder B] [TopologicalSpace B] (x1 : A → B) (x2 : Set A) (x3 : A) (h1 : IsMaxOn x1 x2 x3) [(nhdsWithin (x1 x3) (Set.Iio (x1 x3))).NeBot] [(nhdsWithin (x1 x3) (Set.Ioi (x1 x3))).NeBot]
  ⊢ ¬nhds (x1 x3) ≤ Filter.map x1 (nhdsWithin x3 x2)
```

**102.** Grades 1 and 1. Mathlib, with a description.
First reader: Conjugation is continuous; ordinary.
Second reader: Conjugation by a fixed element is continuous when multiplication is separately continuous. Ordinary lemma.
The theorem `IsTopologicalGroup.continuous_conj`.

```
(A : Type u_1) [TopologicalSpace A] [Inv A] [Mul A] [SeparatelyContinuousMul A] (x1 : A)
  ⊢ Continuous fun (h : A) => x1 * h * x1⁻¹
```

**103.** Grades 1 and 1. Random, notions with 5 to 59 mentions.
First reader: A chosen inverse is a left inverse on a set where the map is injective; ordinary, heavy hypotheses.
Second reader: Under injectivity and mapping conditions, the chosen inverse composed with the function is the identity on the set. Same as number 41.
From `Set.RightInvOn.eqOn` and `Set.InjOn.rightInvOn_of_leftInvOn` and `Set.SurjOn.rightInvOn_invFunOn`. Gone: `Set.LeftInvOn`, `Set.RightInvOn`.

```
(A : Type u_1) (B : Type u_2) [Nonempty A] (x1 : Set A) (x2 : A → B) (x3 : Set A) (x4 : Set B) (h1 : Set.InjOn x2 x1) (h2 : Set.SurjOn x2 x3 x4) (h3 : Set.MapsTo x2 x1 x4) (h4 : Set.MapsTo (Function.invFunOn x2 x3) x4 x1)
  ⊢ Set.EqOn (Function.invFunOn x2 x3 ∘ x2) id x1
```

**104.** Grades 0 and 0. The shortest.
First reader: The neighbourhoods of a point, pulled back by the identity, are nonempty; says nothing.
Second reader: The neighbourhood filter pulled back along the identity is nontrivial. Identity dressing on a trivial fact.
From `IsDenseInducing.comap_nhds_neBot` and `IsDenseEmbedding.isDenseInducing` and `IsDenseEmbedding.id`. Gone: `IsDenseEmbedding`, `IsDenseInducing`.

```
(A : Type u_1) [TopologicalSpace A] (x1 : A)
  ⊢ (Filter.comap id (nhds x1)).NeBot
```

**105.** Grades 1 and 1. Random, from everything that passed.
First reader: A computable predicate on vectors is computable on finite functions; ordinary.
Second reader: A computable predicate on vectors stays computable on functions from a finite index set. Ordinary change of encoding.
From `ComputablePred.computable_of_manyOneReducible` and `ManyOneReducible.mk` and `Computable.vector_ofFn'`. Gone: `ManyOneReducible`, `Computable`.

```
(A : Type u_1) [Primcodable A] (x1 : ℕ) (x2 : List.Vector A x1 → Prop) (h1 : ComputablePred x2)
  ⊢ ComputablePred fun (a : Fin x1 → A) => x2 (List.Vector.ofFn a)
```

**106.** Grades 1 and 1. Random, notions with 5 to 59 mentions.
First reader: The second members of the divisor pairs come in descending order; ordinary, odd notation.
Second reader: In the list of divisor pairs, the second members are in decreasing order. Ordinary list lemma, awkwardly written through the dual order.
From `List.SortedGE.of_map_toDual` and `List.SortedGT.sortedGE` and `Nat.sortedGT_map_snd_divisorsAntidiagonalList`. Gone: `List.SortedGT`, `List.SortedGE`.

```
(x1 : ℕ)
  ⊢ (List.map (⇑OrderDual.toDual) (List.map Prod.snd x1.divisorsAntidiagonalList)).SortedLE
```

**107.** Grades 1 and 1. Random, notions with 5 to 59 mentions.
First reader: A rising and a falling arrangement of the same list are reverses of each other; ordinary.
Second reader: An increasing and a decreasing arrangement of the same list are reverses of each other. Ordinary uniqueness of sorting.
From `List.Perm.eq_reverse_of_sortedLE_of_sortedGE` and `Antitone.sortedGE_ofFn` and `Monotone.sortedLE_ofFn`. Gone: `List.SortedGE`, `List.SortedLE`.

```
(A : Type u_1) [PartialOrder A] (x1 : ℕ) (x2 : Fin x1 → A) (x3 : ℕ) (x4 : Fin x3 → A) (h1 : (List.ofFn x2).Perm (List.ofFn x4)) (h2 : Monotone x2) (h3 : Antitone x4)
  ⊢ List.ofFn x2 = (List.ofFn x4).reverse
```

**108.** Grades 0 and 0. Random, from everything that passed.
First reader: A matroid of infinite rank has infinite ground set; independence is not needed.
Second reader: A matroid of infinite rank has an infinite ground set. Independence of the ground set is not needed.
From `Matroid.IsBase.infinite` and `Matroid.Indep.isBase_of_spanning` and `Matroid.ground_spanning`. Gone: `Matroid.Spanning`, `Matroid.IsBase`.

```
(A : Type u_1) (x1 : Matroid A) [x1.RankInfinite] (h1 : x1.Indep x1.E)
  ⊢ x1.E.Infinite
```

**109.** Grades 1 and 1. The shortest.
First reader: A connected component is connected as a graph; ordinary.
Second reader: The subgraph on a connected component is connected. Ordinary confirmation of the notion.
From `SimpleGraph.Subgraph.Preconnected.coe` and `SimpleGraph.Subgraph.Connected.preconnected` and `SimpleGraph.ConnectedComponent.connected_toSubgraph`. Gone: `SimpleGraph.Subgraph.Connected`, `SimpleGraph.Subgraph.Preconnected`.

```
(A : Type u_1) (x1 : SimpleGraph A) (x2 : x1.ConnectedComponent)
  ⊢ x2.toSubgraph.coe.Preconnected
```

**110.** Grades 1 and 1. The shortest.
First reader: The vertices joined to all others form a complete subgraph; ordinary.
Second reader: Vertices adjacent to all others span a complete graph. Ordinary lemma.
From `SimpleGraph.IsIndContained.isContained` and `SimpleGraph.IsClique.top_isIndContained` and `SimpleGraph.isClique_universalVerts`. Gone: `SimpleGraph.IsClique`, `SimpleGraph.IsIndContained`.

```
(A : Type u_1) (x1 : SimpleGraph A)
  ⊢ (SimpleGraph.completeGraph ↑x1.universalVerts).IsContained x1
```

**111.** Grades 1 and 1. Random, notions with 5 to 59 mentions.
First reader: A sum commutes with its first term exactly if the second does; ordinary.
Second reader: In a left-cancellative semigroup, x+y commutes with x exactly when x commutes with y. Ordinary algebraic lemma.
From `IsAddLeftRegular.addCommute_add_left_iff` and `IsVAddRegular.isAddLeftRegular` and `IsVAddRegular.all`. Gone: `IsVAddRegular`, `IsAddLeftRegular`.

```
(A : Type u_1) [AddSemigroup A] (x1 : A) (x2 : A) [IsLeftCancelVAdd A A]
  ⊢ AddCommute (x1 + x2) x1 ↔ AddCommute x1 x2
```

**112.** Grades 1 and 0. Random, from everything that passed.
First reader: A finite set with two different elements has one that differs from a given element; ordinary, odd wording.
Second reader: A finite set containing two distinct elements has one different from a given element. Disguised by an injective map and preimage.
From `Finset.Nontrivial.exists_ne` and `Set.nontrivial_of_preimage` and `Set.nontrivial_of_pair_subset`. Gone: `Finset.Nontrivial`, `Set.Nontrivial`.

```
(A : Type u_1) (B : Type u_2) (x1 : Finset B) (x2 : A → B) (h1 : Function.Injective x2) (x3 : A) (x4 : A) (h2 : x3 ≠ x4) (h3 : {x3, x4} ⊆ x2 ⁻¹' ↑x1) (x5 : B)
  ⊢ ∃ b ∈ x1, b ≠ x5
```

**113.** Grades 1 and 1. Random, from everything that passed.
First reader: The closure of a connected set with two points lies in the perfect kernel; ordinary corollary.
Second reader: If a nondegenerate connected set has closure inside C, that closure lies in the perfect kernel of C. Useful, slightly technical.
From `Perfect.subset_perfectKernel` and `Preperfect.perfect_closure` and `IsPreconnected.preperfect_of_nontrivial`. Gone: `Preperfect`, `Perfect`.

```
(A : Type u_1) [TopologicalSpace A] (x1 : Set A) (x2 : Set A) [T1Space A] (h1 : x2.Nontrivial) (h2 : IsPreconnected x2) (h3 : closure x2 ⊆ x1)
  ⊢ closure x2 ⊆ perfectKernel x1
```

**114.** Grades 0 and 0. Random, from everything that passed.
First reader: A finite type has at most as many elements as with one more; hypothesis not needed.
Second reader: A finite type is no larger than its type of optional values. The relational hypothesis always holds.
From `Fintype.card_le_card_of_rightTotal_unique` and `Relator.LeftUnique.flip` and `Option.Mem.leftUnique`. Gone: `Relator.LeftUnique`, `Relator.RightUnique`.

```
(A : Type u_1) [Fintype (Option A)] [Fintype A] (h1 : Relator.RightTotal (flip fun (x1 : A) (x2 : Option A) => x1 ∈ x2))
  ⊢ Fintype.card A ≤ Fintype.card (Option A)
```

**115.** Grades 1 and 1. Random, from everything that passed.
First reader: The keys of a finite map are contained in their union with other keys; ordinary.
Second reader: The keys of a finite map form a sub-multiset of their duplicate-free union with another multiset. Small bookkeeping lemma.
From `Multiset.le_ndunion_left` and `Multiset.NodupKeys.nodup_keys` and `Finmap.nodupKeys`. Gone: `Multiset.NodupKeys`, `Multiset.Nodup`.

```
(A : Type u_1) (B : A → Type u_2) [DecidableEq A] (x1 : Finmap fun (a : A) => B a) (x2 : Multiset A)
  ⊢ x1.entries.keys ≤ x1.entries.keys.ndunion x2
```

**116.** Grades 1 and 1. Random, from everything that passed.
First reader: Equivalent points of a preorder lie in the same Scott open sets; ordinary.
Second reader: A Scott open set contains both or neither of two order-equivalent points. Small, ordinary consequence of being an upper set.
From `DirSupInacc.mem_iff_of_antisymmRel` and `DirSupInacc.of_compl` and `Topology.IsScott.dirSupClosed_of_isClosed`. Gone: `DirSupClosed`, `DirSupInacc`.

```
(A : Type u_1) [Preorder A] [TopologicalSpace A] [Topology.IsScott A Set.univ] (x1 : Set A) [IsClosed x1ᶜ] (x2 : A) (x3 : A) (h1 : AntisymmRel (fun (x1 x2 : A) => x1 ≤ x2) x2 x3)
  ⊢ x2 ∈ x1 ↔ x3 ∈ x1
```

**117.** Grades 1 and 2. Mathlib, with a description.
First reader: An isometry is a topological embedding; ordinary, often used.
Second reader: Every isometry from an extended metric space is a topological embedding. Clean standard textbook proposition.
The theorem `Isometry.isEmbedding`.

```
(A : Type u) (B : Type v) [EMetricSpace A] [PseudoEMetricSpace B] (x1 : A → B) (h1 : Isometry x1)
  ⊢ Topology.IsEmbedding x1
```

**118.** Grades 1 and 1. Random, from everything that passed.
First reader: Multiples of a nonzero element of a torsion-free cancellative monoid are all different; ordinary.
Second reader: In a torsion-free monoid with cancellation, distinct multiples of a nonzero element are distinct. Ordinary lemma on infinite order.
From `IsAddRightRegular.nsmul_injective` and `IsVAddRegular.isAddRightRegular` and `IsVAddRegular.all`. Gone: `IsVAddRegular`, `IsAddRightRegular`.

```
(A : Type u_1) [AddMonoid A] [IsAddTorsionFree A] (x1 : A) [IsLeftCancelVAdd Aᵃᵒᵖ A] (h1 : x1 ≠ 0)
  ⊢ Function.Injective fun (n : ℕ) => n • x1
```

**119.** Grades 0 and 0. Random, from everything that passed.
First reader: A space sits in its one-point compactification with its own topology; noncompactness is not needed.
Second reader: The inclusion into the one-point compactification induces the topology. Always true; noncompactness is not needed.
From `Topology.IsEmbedding.isInducing` and `IsDenseEmbedding.isEmbedding` and `OnePoint.isDenseEmbedding_coe`. Gone: `IsDenseEmbedding`, `Topology.IsEmbedding`.

```
(A : Type u_1) [TopologicalSpace A] [NoncompactSpace A]
  ⊢ Topology.IsInducing OnePoint.some
```

**120.** Grades 2 and 2. The shortest.
First reader: The rational numbers are dense; basic theorem of analysis.
Second reader: The rational numbers are dense (target type not shown, presumably the reals). Basic, clean fact with its own place in every textbook.
From `IsDenseInducing.closure_range` and `IsDenseEmbedding.isDenseInducing` and `Rat.isDenseEmbedding_coe_real`. Gone: `IsDenseInducing`, `IsDenseEmbedding`.

```

  ⊢ closure (Set.range Rat.cast) = Set.univ
```
