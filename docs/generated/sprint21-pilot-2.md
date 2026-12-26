# Sprint 21: the second pilot

60 random seeds of level 1 that passed every filter after the repair, in random order, with the grade that Claude gave each. The draws are not those of the [first pilot](sprint21-pilot-1.md). The grades are explained in [`sprint-21.md`](../sprint-21.md). Letters are types, and `x1`, `x2` and so on are objects.

Grade 0: 19. Grade 1: 40. Grade 2: 1. Grade 3: 0. At least 1: 41, and 45 were asked.

**1.** Grade 1.

```
(A : Type u_1) (x1 : ℕ) (h1 : Function.IsConst (List.replicate x1)) (h2 : x1 ≠ 0)
  ⊢ Subsingleton A
```

**2.** Grade 1.

```
(x1 : NNReal) (x2 : NNReal) (x3 : NNReal) (h1 : x2 < x1 / x3)
  ⊢ x1 ≠ x2 * x3
```

**3.** Grade 1.

```
(A : Type u_1) [RCLike A] (B : Type u_2) [MeasurableSpace B] (x1 : ℝ → B) (h1 : Measurable x1)
  ⊢ Measurable fun a => (↑a, x1 a)
```

**4.** Grade 1.

```
(A : Type u_1) (B : Type u_2) [MeasurableSpace B] (x1 : A → B) (x2 : PMF A) [MeasurableSpace A] (h1 : Measurable x1)
  ⊢ (MeasureTheory.Measure.map x1 x2.toMeasure).restrict (PMF.map x1 x2).support = MeasureTheory.Measure.map x1 x2.toMeasure
```

**5.** Grade 1.

```
(A : Type u_1) (x1 : Ordinal.{u_2}) (x2 : Ordinal.{u_2} → A) [LinearOrder A] (h1 : Order.IsNormal x2) (h2 : 1 < x1)
  ⊢ Order.IsNormal (x2 ∘ fun x => x1 ^ x)
```

**6.** Grade 1.

```
(A : Type u_1) [Fintype A] [DecidableEq A] (x1 : Equiv.Perm A) (x2 : ℕ) (h1 : Fintype.card A < x2 + 2) (h2 : x2 ∈ x1.cycleType)
  ⊢ x1.cycleType ≤ {x2}
```

**7.** Grade 0: half of the definition of a least upper bound, spelled out.

```
(A : Type u_1) [LinearOrder A] (x1 : Cardinal.{u_2} → A) (h1 : Order.IsNormal x1) (x2 : Cardinal.{u_2}) (h2 : x2.IsInaccessible)
  ⊢ x1 x2 ∈ lowerBounds (upperBounds (x1 '' Set.Iio x2))
```

**8.** Grade 1.

```
(A : Type u_1) (x1 : List A) (x2 : x1.Cursor) (x3 : ℕ) (h1 : x1.length ≤ x3)
  ⊢ x2.prefix.length ≤ x3
```

**9.** Grade 1.

```
(A : Type u_1) (x1 : SimpleGraph A) (x2 : A) (x3 : A) (x4 : x1.Walk x2 x3) (x5 : ℕ) (h1 : (x4.take x5).IsPath)
  ⊢ x4.Nil ∨ x5 = 0 ↔ x2 = x4.getVert x5
```

**10.** Grade 0: the hypothesis `0 ^ 2 ≤ x1` is not needed.

```
(x1 : ℝ) (x2 : ℝ) (x3 : ℝ) (h1 : x2 ≤ x3) (h2 : 0 ^ 2 ≤ x1)
  ⊢ √x1 * x2 ≤ √x1 * x3
```

**11.** Grade 1.

```
(A : Type u_1) [Preorder A] (x1 : A) (x2 : A) (x3 : A) [Std.Total fun x1 x2 => x1 ≤ x2] (h1 : ¬x2 ≤ x1) (h2 : x2 ≤ x3)
  ⊢ x1 ≤ x3
```

**12.** Grade 0: two known facts joined with "and".

```
(A : Type u_1) [Semifield A]
  ⊢ IsCancelMulZero A ∧ Nontrivial A
```

**13.** Grade 2.

```
(A : Type u_1) (B : Type u_2) [DecidableEq A] [Fintype A] [CommRing B] (x1 : Matrix A A B) (h1 : IsLeftRegular x1.det)
  ⊢ IsLeftRegular x1
```

**14.** Grade 1.

```
(A : Type u_1) [TopologicalSpace A] (x1 : Set A) [Preorder A] [Topology.IsScott A Set.univ] [IsClosed x1]
  ⊢ UpperScottContinuous fun x => x ∈ x1ᶜ
```

**15.** Grade 0: a set that is everything lies in any filter.

```
(A : Type u_1) (x1 : Filter A) (x2 : Set A) (x3 : A → Matroid A) (h1 : ∀ (a : A), (x3 a).IsLoop a) (h2 : ∀ (a : A), (x3 a).IsFlat x2)
  ⊢ x2 ∈ x1
```

**16.** Grade 1.

```
(A : Type u_1) (B : Type u_2) [MeasurableSpace A] (x1 : MeasureTheory.Measure A) (x2 : A → B) (x3 : Set B) [MeasurableSpace B] (h1 : AEMeasurable x2 x1) (h2 : MeasurableSet x3) (h3 : ∀ (a : A), a ∈ x2 ⁻¹' x3)
  ⊢ x3 ∈ MeasureTheory.ae (MeasureTheory.Measure.map x2 x1)
```

**17.** Grade 0: three of the hypotheses are not needed.

```
(x1 : ℕ) (x2 : ℕ) (x3 : ℕ) (h1 : (x2, x3) ∈ x1.factorization.graph) (h2 : Nat.Prime x2) (h3 : x1 ≠ 0) (h4 : x2 ∣ x1)
  ⊢ 0 < x3
```

**18.** Grade 1.

```
(A : Type u_1) (x1 : A × Set A) (x2 : A) [PseudoMetricSpace A] [MeasurableSpace A] (x3 : MeasureTheory.Measure A) (x4 : VitaliFamily x3) (x5 : A → Set (Set A)) (h1 : x4.FineSubfamilyOn x5 {x2}) (h2 : x1 ∈ h1.index)
  ⊢ x1.1 = x2
```

**19.** Grade 1.

```
(A : Type u_1) (B : Type u_2) [PseudoEMetricSpace B] [TopologicalSpace A] [Add B] (x1 : A → B) (x2 : A → B) (x3 : A) [ContinuousAdd B] (h1 : ContinuousAt x1 x3) (h2 : ContinuousAt x2 x3)
  ⊢ oscillation (fun i => x1 i + x2 i) x3 = 0
```

**20.** Grade 1.

```
(A : Type u_1) (B : Type u_2) [CategoryTheory.Category.{u_3, u_1} A] [CategoryTheory.Category.{u_4, u_2} B] (x1 : CategoryTheory.Functor A B) (h1 : Function.Surjective x1.obj)
  ⊢ x1.essImage = ⊤
```

**21.** Grade 1.

```
(A : Type u_1) (B : Type u_2) [TopologicalSpace A] (x1 : B → A) (x2 : Filter B) (x3 : Set B) (x4 : A)
  ⊢ Filter.Tendsto x1 (x2 ⊓ Filter.principal x3) (nhds x4) ↔ ∀ (s : Set A), IsOpen s → x4 ∈ s → (PFun.res x1 x3).core s ∈ x2
```

**22.** Grade 0: only repeats what an interior is.

```
(A : Type u_1) [TopologicalSpace A] (x1 : Set A) (x2 : Set A) (h1 : x1 ∈ nhdsSet (interior {x | x ∈ x1 → x ∈ x2}))
  ⊢ x2 ∈ nhdsSet (interior {x | x ∈ x1 → x ∈ x2})
```

**23.** Grade 1.

```
(A : Type u_1) [AddGroup A] (x1 : A) (x2 : A) [Preorder A] (h1 : x2 < x1)
  ⊢ x1 - x2 ≠ 0
```

**24.** Grade 1.

```
(x1 : ℕ) (x2 : OrderedFinpartition x1) (x3 : Fin x2.length) (A : Type u_1) [Preorder A] (x4 : Fin x1 → A) (h1 : StrictMono x4)
  ⊢ StrictMono (x4 ∘ x2.emb x3)
```

**25.** Grade 1.

```
(A : Type u_1) (B : Type u_2) [Preorder A] (x1 : A) (x2 : A) [SMul A B] [Preorder B] [Zero B] [SMulPosReflectLT A B] (x3 : B) (h1 : 0 ≤ x3) (h2 : x1 • x3 < x2 • x3)
  ⊢ x1 ≤ x2
```

**26.** Grade 1.

```
(A : Type u_1) (B : Type u_2) (x1 : Matrix B B A) [Zero A] [One A] (h1 : x1.IsAdjMatrix) (x2 : B) (x3 : B)
  ⊢ x1 x3 x2 = x1 x2 x3
```

**27.** Grade 1.

```
(A : Type u_1) (B : Type u_2) [AddMonoid B] [TopologicalSpace A] (x1 : B) (x2 : B → A)
  ⊢ Filter.Tendsto (SymbolicDynamics.FullShift.shift x1) (nhds x2) (nhds (SymbolicDynamics.FullShift.shift x1 x2))
```

**28.** Grade 1.

```
(A : Type u_1) (B : Type u_2) [Preorder A] [Preorder B] [GradeOrder A B] [LocallyFiniteOrder B] (x1 : B) (x2 : B) (h1 : x1 ⋖ x2)
  ⊢ grade A x1 < grade A x2
```

**29.** Grade 1.

```
(A : Type u_1) [Preorder A] [Group A] (x1 : A) (x2 : A) [MulLeftMono A] [MulRightMono A] (h1 : x1⁻¹ < x2)
  ⊢ x2⁻¹ ≤ x1
```

**30.** Grade 0: the definition of a connected space.

```
(A : Type u_1) [TopologicalSpace A] [IrreducibleSpace A]
  ⊢ PreconnectedSpace A ∧ Nonempty A
```

**31.** Grade 1.

```
(A : Type u_1) [Preorder A] (B : Type u_2) (x1 : B → A) (x2 : A) [TopologicalSpace A] [OrderClosedTopology A] [Preorder B] [IsDirectedOrder B] [Nonempty B] (h1 : Monotone x1) (h2 : Filter.Tendsto x1 Filter.atTop (nhds x2)) (x3 : A)
  ⊢ x2 ≤ x3 ↔ x3 ∈ upperBounds (Set.range x1)
```

**32.** Grade 0: an equation inside a list of copies.

```
(A : Type u_1) (B : Type u_2) [RCLike A] [NormedAddCommGroup B] [InnerProductSpace A B] [CompleteSpace B] (x1 : B → A) (x2 : B) (x3 : B) (x4 : ℕ) (h1 : x4 ≠ 0) (h2 : HasGradientAt x1 x3 x2)
  ⊢ List.replicate x4 (gradient x1 x2) = List.replicate x4 x3
```

**33.** Grade 0: the definition of <, spelled out.

```
(A : Type u_1) (B : Type u_2) [Membership B A] [Preorder A] [IsMemLE A B] (x1 : A) (x2 : A) (x3 : A) (h1 : x1 ≤ x3) (h2 : x3 < x2)
  ⊢ x1 ≤ x2 ∧ ∃ x ∈ x2, x ∉ x1
```

**34.** Grade 1.

```
(A : Type u_1) [Ring A] [LinearOrder A] [FloorRing A] (x1 : A) (x2 : ℤ) (x3 : A) (h1 : x1 < x3) (h2 : x3 ≤ ↑x2)
  ⊢ ⌊x1⌋ < x2
```

**35.** Grade 1.

```
(x1 : ℝ) (x2 : ℝ) (h1 : 0 < x1)
  ⊢ x1 ^ x2 = Real.exp (x2 * Real.log x1)
```

**36.** Grade 1.

```
(A : Type u_1) [Preorder A] [DecidableLT A] (x1 : ℕ) (x2 : Fin x1 → A) (x3 : Fin x1) (h1 : Monotone x2)
  ⊢ ¬↑x3 < {i | x2 i < x2 x3}.card
```

**37.** Grade 0: a set that is everything lies in any filter.

```
(A : Type u_1) (x1 : Filter A) (x2 : Set A) (B : A → Type u_2) [(a : A) → Semiring (B a)] [(a : A) → PartialOrder (B a)] [∀ (a : A), IsStrictOrderedRing (B a)] [(a : A) → Convexity.ConvexSpace (B a) A] (h1 : ∀ (a : A), Convexity.IsStarConvexSet (B a) a x2) (h2 : ∀ (a : A), x2.Nonempty)
  ⊢ x2 ∈ x1
```

**38.** Grade 0: "at top" written as minus "at bottom".

```
(A : Type u_1) [AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A] (B : Type u_2) (x1 : A → B) [Preorder B] [IsDirectedOrder A] (h1 : Antitone x1)
  ⊢ Filter.Tendsto x1 (Filter.comap Neg.neg Filter.atBot) Filter.atBot ↔ ∀ (b : B), ∃ a, x1 a ≤ b
```

**39.** Grade 1.

```
(x1 : ℝ → ℝ) (x2 : ℝ) (h1 : Measurable x1)
  ⊢ Measurable (x1 * ProbabilityTheory.exponentialPDFReal x2)
```

**40.** Grade 1.

```
(A : Type u_1) [TopologicalSpace A] (x1 : Set A) (x2 : Set A) (B : Type u_2) [TopologicalSpace B] (x3 : A → B) (h1 : Topology.IsInducing x3) [IsClosed x1] [IsClosed x2] (x4 : A) (h2 : x3 x4 ∈ closure (x3 '' (x1 ∩ x2)))
  ⊢ x4 ∈ x1 ∩ x2
```

**41.** Grade 1.

```
(A : Type u_1) [MeasurableSpace A] (x1 : MeasureTheory.Measure A) (x2 : Set A) (x3 : A → ENNReal) (h1 : MeasurableSet x2) (h2 : x1 x2 = 0)
  ⊢ ∫⁻ (x : A), x3 x ∂x1.withDensity (x2.indicator 1) = 0
```

**42.** Grade 1.

```
(A : Type u_1) (x1 : SimpleGraph A) (x2 : A) (x3 : A) (x4 : A) (x5 : x1.Walk x3 x4) (x6 : x1.Walk x4 x2)
  ⊢ (x6.reverse.append x5.reverse).support = (x5.append x6).support.reverse
```

**43.** Grade 1.

```
(A : Type u_1) [TopologicalSpace A] [Preorder A] [Topology.IsScottHausdorff A Set.univ] (x1 : Set A) (x2 : Set A) [IsClosed x1] (h1 : IsOpen x2)
  ⊢ DirSupClosed (x1 \ x2)
```

**44.** Grade 1.

```
(A : Type u_1) [Preorder A] [Monoid A] (x1 : A) (x2 : A) (x3 : A) [MulLeftMono A] (h1 : IsUnit x1) (x4 : A) (h2 : x1 * x2 ≤ x4) (h3 : x4 ≤ x1 * x3)
  ⊢ x2 ≤ x3
```

**45.** Grade 0: two known facts joined with "and", on a copy of the type.

```
(A : Type u_1) [Add A] [IsCancelAdd A]
  ⊢ IsLeftCancelAdd (ULift.{u_2, u_1} A) ∧ IsRightCancelAdd (ULift.{u_2, u_1} A)
```

**46.** Grade 0: a constant function in disguise.

```
(A : Type u_1) (B : Type u_2) (x1 : Set (Set A)) (h1 : MeasureTheory.IsSetSemiring x1) (x2 : MeasureTheory.AddContent ENNReal x1) (x3 : Set A) (x4 : Set B) (h2 : x3 ∉ x1)
  ⊢ (fun a => (MeasureTheory.AddContent.extend h1 x2) x3) '' x4 = (fun a => ⊤) '' x4
```

**47.** Grade 1.

```
(A : Type u_1) (x1 : Matrix A A ℤ) (h1 : x1.IsGeneralizedCartan) (x2 : A) (x3 : A) (h2 : x2 ≠ x3)
  ⊢ x1.transpose x2 x3 ≤ 0
```

**48.** Grade 1.

```
(x1 : ℤ) (x2 : ℕ) (x3 : ℕ) (h1 : 1 < x1) (h2 : x2 < x3)
  ⊢ x1 ^ x2 ≤ x1 ^ x3
```

**49.** Grade 1.

```
(A : Type u_1) [CategoryTheory.Category.{u_2, u_1} A] (x1 : A) (x2 : A) (x3 : x1 ≅ x2) (x4 : A)
  ⊢ Function.Bijective fun x => CategoryTheory.CategoryStruct.comp x x3.hom
```

**50.** Grade 0: the hypothesis is not needed.

```
(A : Type u_1) (B : Type u_2) (x1 : A → A → Prop) (x2 : B → B → Prop) (C : Sort u_3) (x3 : C → Set (A ≃ B)) (h1 : Set.iUnion x3 = Set.univ) (x4 : C)
  ⊢ Function.Injective ((x3 x4).restrictPreimage RelIso.toEquiv)
```

**51.** Grade 1.

```

  ⊢ Function.Injective Cardinal.preBeth
```

**52.** Grade 0: the assumptions contradict each other.

```
(A : Type u_1) (B : Type u_2) [DecidableEq B] (x1 : Finset A) (x2 : A → Finset B) [NonAssocRing A] (x3 : ℤ) [SubringClass (Finset A) A]
  ⊢ x2 ↑x3 ⊆ x1.biUnion x2
```

**53.** Grade 1.

```
(A : Type u_1) [SeminormedAddCommGroup A] (B : Type u_2) [UniformSpace B] (x1 : ℝ → A) (x2 : ℝ) (x3 : ℝ) (x4 : A → B) (x5 : Set A) (h1 : UniformContinuousOn x4 x5) (h2 : AbsolutelyContinuousOnInterval x1 x2 x3) (h3 : Set.MapsTo x1 (Set.uIcc x2 x3) x5)
  ⊢ UniformContinuousOn (x4 ∘ x1) (Set.uIcc x2 x3)
```

**54.** Grade 0: the first half repeats the second.

```
(A : Type u_1) (B : Type u_2) [Preorder A] [Preorder B] (x1 : A → B) (x2 : A) (x3 : Set A) (h1 : ∀ x ∈ x3, x ≤ x2) (h2 : StrictMono x1)
  ⊢ (∀ b ∈ x3, b < x2 → x1 b < x1 x2) ∧ StrictMonoOn x1 x3
```

**55.** Grade 0: says nothing.

```
[UnivLE.{u_1, u_2}] (A : Type u_1)
  ⊢ ∃ c, Cardinal.lift.{u_2, u_1} (Cardinal.mk A) ≤ Cardinal.lift.{u_1, u_2} c
```

**56.** Grade 1.

```
(A : Type u_1) [TopologicalSpace A] (x1 : ℝ → A) (h1 : Continuous x1)
  ⊢ Continuous fun x => (x1 x, x.smoothTransition)
```

**57.** Grade 0: the hypothesis already says that the sets are equal.

```
(A : Type u_1) [TopologicalSpace A] (x1 : Set A) (x2 : Set A) (h1 : ∀ (x : A), x1 =ᶠ[nhds x] x2)
  ⊢ interior x1 = interior x2
```

**58.** Grade 1.

```
(A : Type u_1) [Preorder A] (B : Type u_2) [SMul B A] (x1 : B) (x2 : A) (x3 : B) [Preorder B] [Zero A] [SMulPosMono B A] [SMulPosReflectLE B A] (h1 : 0 < x2) (h2 : x1 • x2 < x3 • x2)
  ⊢ x1 ≤ x3
```

**59.** Grade 0: the definition of the product structure.

```
(A : Type u_1) (B : Type u_2) [MeasurableSpace A] [MeasurableSpace B]
  ⊢ MeasurableSpace.comap Prod.fst m₂ ≤ Prod.instMeasurableSpace
```

**60.** Grade 1.

```

  ⊢ (RingHom.toMorphismProperty fun {R S} [CommRing R] [CommRing S] => RingHom.QuasiFinite).IsStableUnderCobaseChange
```
