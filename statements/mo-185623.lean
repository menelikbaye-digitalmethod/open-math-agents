import Mathlib

/-!
# Are there analogs of smooth partitions of unity and good open covers for PL-manifolds?

Source: https://mathoverflow.net/questions/185623 (Dmitri Pavlov, 28 October 2014)
Credit: @sobrien032

Question (MathOverflow 185623, Dmitri Pavlov, 28 October 2014).
"A PL good open cover of a PL-manifold is a locally finite open cover {U_(i)} such that every
finite intersection of U_(i) is either empty or PL-isomorphic to R^(n).
A PL partition of unity subordinate to an open cover {U_(i)} of a PL-manifold X is a family of
nonnegative PL-functions f_(i): X→R such that supp f_(i) is a subset of U_(i), supp f_(i) form a
locally finite family, and the sum of f_(i) is 1.
Do PL-manifolds admit PL good open covers? Do open covers of PL-manifolds admit subordinate PL
partitions of unity?"

`main` states the affirmative answer to both questions.

Definitions and conventions:
* A closed convex polyhedron (`IsClosedPolyhedron`) in `ℝ^m` (`Fin m → ℝ`) is a finite intersection
  of closed half-spaces `{x | l j x ≤ c j}`.
* A map `f : (Fin m → ℝ) → E` (for a real vector space `E`, in particular `E = Fin n → ℝ` or
  `E = ℝ`) is piecewise linear on an open set `U ⊆ ℝ^m` (`IsPLOn f U`) if every point `x ∈ U` has
  a neighborhood covered by finitely many closed convex polyhedra contained in `U` on each of which
  `f` agrees with an affine map. This is equivalent to the standard Rourke-Sanderson / Hudson
  definition of a PL map on an open subset of Euclidean space.
* `plGroupoid n : StructureGroupoid (Fin n → ℝ)` is the structure groupoid of open partial
  homeomorphisms of `Fin n → ℝ` that are PL on their source and whose inverse is PL on their
  target.
* A PL `n`-manifold is a Hausdorff paracompact topological space `X` equipped with a charted space
  structure modelled on `Fin n → ℝ` whose transition maps lie in `plGroupoid n`
  (`[T2Space X] [ParacompactSpace X] [ChartedSpace (Fin n → ℝ) X] [HasGroupoid X (plGroupoid n)]`).
  Paracompactness and Hausdorffness are standard manifold separation axioms (in particular covering
  every second-countable Hausdorff PL manifold, while excluding non-paracompact spaces such as the
  long line).
* An open subset `V ⊆ X` is PL-isomorphic to `ℝ^n` when the induced open submanifold
  `⟨V, hV⟩ : TopologicalSpace.Opens X` admits a `Structomorph (plGroupoid n)` to `Fin n → ℝ`.
* In `IsPLGoodOpenCover`, "every finite intersection of U_i" means every nonempty finite
  intersection `⋂ i ∈ s, U i` (`s : Finset ι`, `s.Nonempty`), following the standard convention
  (the empty intersection is the entire manifold `X`, which need not be `ℝ^n`).
* A PL function `f : X → ℝ` (`IsPLFun f`) is a continuous function whose chart representation
  `f ∘ (chartAt (Fin n → ℝ) x).symm` is PL on `(chartAt (Fin n → ℝ) x).target` for every `x : X`.
* The support of `f i` is the topological support `tsupport (f i) = closure (Function.support (f i))`,
  and the pointwise sum is `∑ᶠ i, f i x` (finite at each point by local finiteness of supports).
* Nothing from the mathematical questions was dropped.
-/

namespace OMA.S_mo_185623

/-- A closed convex polyhedron in `ℝ^m`, defined as a finite intersection of closed half-spaces. -/
def IsClosedPolyhedron {m : ℕ} (P : Set (Fin m → ℝ)) : Prop :=
  ∃ (k : ℕ) (l : Fin k → (Fin m → ℝ) →ₗ[ℝ] ℝ) (c : Fin k → ℝ),
    P = ⋂ j, {x | l j x ≤ c j}

/-- A map `f : (Fin m → ℝ) → E` is piecewise linear (PL) on `U ⊆ ℝ^m` if every `x ∈ U` has a
neighborhood covered by finitely many closed convex polyhedra contained in `U` on each of which
`f` agrees with an affine map. -/
def IsPLOn {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : (Fin m → ℝ) → E) (U : Set (Fin m → ℝ)) : Prop :=
  ∀ x ∈ U, ∃ (r : ℕ) (P : Fin r → Set (Fin m → ℝ))
    (A : Fin r → (Fin m → ℝ) →ᵃ[ℝ] E),
    (∀ j, IsClosedPolyhedron (P j)) ∧
    (⋃ j, P j) ∈ nhds x ∧
    (∀ j, P j ⊆ U) ∧
    (∀ j, Set.EqOn f (A j) (P j))

/-- The pregroupoid of piecewise linear maps on open subsets of `Fin n → ℝ`. -/
noncomputable def plPregroupoid (n : ℕ) : Pregroupoid (Fin n → ℝ) where
  property := IsPLOn
  comp := by
    intro f g u v hf hg hu hv huv x hx
    classical
    obtain ⟨r₁, P, A, hPpoly, hPnhds, hPsub, hPeq⟩ := hf x hx.1
    obtain ⟨r₂, Q, B, hQpoly, hQnhds, hQsub, hQeq⟩ := hg (f x) hx.2
    have hPclosed : ∀ a, IsClosed (P a) := by
      intro a
      obtain ⟨k, l, c, hPa⟩ := hPpoly a
      rw [hPa]
      exact isClosed_iInter fun j =>
        isClosed_le (LinearMap.continuous_of_finiteDimensional (l j)) continuous_const
    have hfcont : ContinuousAt f x := by
      rw [ContinuousAt, Filter.tendsto_def]
      intro W hW
      have h1 : ∀ a : Fin r₁, (if x ∈ P a then A a ⁻¹' W else (P a)ᶜ) ∈ nhds x := by
        intro a
        by_cases hxa : x ∈ P a
        · rw [if_pos hxa]
          have hAx : A a x = f x := (hPeq a hxa).symm
          exact (AffineMap.continuous_of_finiteDimensional (A a)).continuousAt.preimage_mem_nhds
            (hAx.symm ▸ hW)
        · rw [if_neg hxa]
          exact (hPclosed a).isOpen_compl.mem_nhds hxa
      have hmem : (⋃ a, P a) ∩ (⋂ a, if x ∈ P a then A a ⁻¹' W else (P a)ᶜ) ∈ nhds x :=
        Filter.inter_mem hPnhds (Filter.iInter_mem.mpr h1)
      refine Filter.mem_of_superset hmem fun y hy => ?_
      obtain ⟨a, hya⟩ := Set.mem_iUnion.mp hy.1
      have hy2 := Set.mem_iInter.mp hy.2 a
      by_cases hxa : x ∈ P a
      · rw [if_pos hxa] at hy2
        change f y ∈ W
        rw [hPeq a hya]
        exact hy2
      · rw [if_neg hxa] at hy2
        exact (hy2 hya).elim
    have hnhds : (u ∩ f ⁻¹' v) ∩ f ⁻¹' (⋃ b, Q b) ∈ nhds x :=
      Filter.inter_mem (huv.mem_nhds hx) (hfcont.preimage_mem_nhds hQnhds)
    obtain ⟨ε, hεpos, hεsub⟩ := Metric.mem_nhds_iff.mp hnhds
    let C : Set (Fin n → ℝ) := Metric.closedBall x (ε / 2)
    have hCsub_ball : C ⊆ Metric.ball x ε :=
      Metric.closedBall_subset_ball (half_lt_self hεpos)
    have hCsub : C ⊆ (u ∩ f ⁻¹' v) ∩ f ⁻¹' (⋃ b, Q b) := hCsub_ball.trans hεsub
    have hCnhds : C ∈ nhds x := Metric.closedBall_mem_nhds x (half_pos hεpos)
    have hCpoly : IsClosedPolyhedron C := by
      refine ⟨n + n, Fin.addCases (fun i => LinearMap.proj i) (fun i => -LinearMap.proj i),
        Fin.addCases (fun i => x i + ε / 2) (fun i => -(x i - ε / 2)), ?_⟩
      ext y
      simp only [C, Metric.mem_closedBall, dist_pi_le_iff (le_of_lt (half_pos hεpos)),
        Real.dist_eq, abs_sub_le_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro hy j
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · simp only [Fin.addCases_left, LinearMap.proj_apply]
          linarith [(hy i).1]
        · simp only [Fin.addCases_right, LinearMap.neg_apply, LinearMap.proj_apply]
          linarith [(hy i).2]
      · intro hy i
        have h1 := hy (Fin.castAdd n i)
        have h2 := hy (Fin.natAdd n i)
        simp only [Fin.addCases_left, Fin.addCases_right, LinearMap.proj_apply,
          LinearMap.neg_apply] at h1 h2
        constructor <;> linarith
    have hPolyInter : ∀ S T : Set (Fin n → ℝ),
        IsClosedPolyhedron S → IsClosedPolyhedron T → IsClosedPolyhedron (S ∩ T) := by
      rintro S T ⟨k₁, l₁, c₁, rfl⟩ ⟨k₂, l₂, c₂, rfl⟩
      refine ⟨k₁ + k₂, Fin.addCases l₁ l₂, Fin.addCases c₁ c₂, ?_⟩
      ext y
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩ j
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · simpa using h1 i
        · simpa using h2 i
      · intro h
        exact ⟨fun i => by simpa using h (Fin.castAdd k₂ i),
          fun i => by simpa using h (Fin.natAdd k₁ i)⟩
    have hPolyPre : ∀ (T : Set (Fin n → ℝ)) (M : (Fin n → ℝ) →ᵃ[ℝ] (Fin n → ℝ)),
        IsClosedPolyhedron T → IsClosedPolyhedron (M ⁻¹' T) := by
      rintro T M ⟨k, l, c, rfl⟩
      refine ⟨k, fun j => (l j).comp M.linear, fun j => c j - l j (M 0), ?_⟩
      ext y
      simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq, LinearMap.comp_apply]
      refine forall_congr' fun j => ?_
      have hMy : M y = M.linear y + M 0 := by
        have := M.map_vadd 0 y
        simp only [vadd_eq_add, add_zero] at this
        simpa [add_comm] using this
      rw [hMy, map_add]
      constructor <;> intro h <;> linarith
    let e := finProdFinEquiv (m := r₁) (n := r₂)
    refine ⟨r₁ * r₂,
      fun idx => C ∩ P (e.symm idx).1 ∩ A (e.symm idx).1 ⁻¹' Q (e.symm idx).2,
      fun idx => (B (e.symm idx).2).comp (A (e.symm idx).1),
      ?_, ?_, ?_, ?_⟩
    · intro idx
      exact hPolyInter _ _ (hPolyInter _ _ hCpoly (hPpoly _)) (hPolyPre _ _ (hQpoly _))
    · refine Filter.mem_of_superset (Filter.inter_mem hCnhds hPnhds) fun y hy => ?_
      obtain ⟨a, hya⟩ := Set.mem_iUnion.mp hy.2
      obtain ⟨b, hyb⟩ := Set.mem_iUnion.mp (hCsub hy.1).2
      refine Set.mem_iUnion.mpr ⟨e (a, b), ?_⟩
      simp only [Equiv.symm_apply_apply, Set.mem_inter_iff, Set.mem_preimage]
      refine ⟨⟨hy.1, hya⟩, ?_⟩
      rw [← hPeq a hya]
      exact hyb
    · intro idx y hy
      exact (hCsub hy.1.1).1
    · intro idx y hy
      simp only [Function.comp_apply, AffineMap.coe_comp]
      rw [hPeq _ hy.1.2, hQeq _ hy.2]
  id_mem := by
    intro x _
    refine ⟨1, fun _ => Set.univ, fun _ => AffineMap.id ℝ (Fin n → ℝ), ?_, ?_, ?_, ?_⟩
    · intro _; exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
    · simp [Set.iUnion_const]
    · intro _; exact Set.subset_univ _
    · intro _ _ _; rfl
  locality := by
    intro f u _ hloc x hx
    obtain ⟨v, _, hxv, hfv⟩ := hloc x hx
    obtain ⟨r, P, A, hPpoly, hPnhds, hPsub, hPeq⟩ := hfv x ⟨hx, hxv⟩
    exact ⟨r, P, A, hPpoly, hPnhds, fun j => (hPsub j).trans Set.inter_subset_left, hPeq⟩
  congr := by
    intro f g u _ hfg hf x hx
    obtain ⟨r, P, A, hPpoly, hPnhds, hPsub, hPeq⟩ := hf x hx
    exact ⟨r, P, A, hPpoly, hPnhds, hPsub,
      fun j y hy => (hfg y (hPsub j hy)).trans (hPeq j hy)⟩

/-- The structure groupoid of piecewise linear homeomorphisms between open subsets of `ℝ^n`. -/
noncomputable def plGroupoid (n : ℕ) : StructureGroupoid (Fin n → ℝ) :=
  (plPregroupoid n).groupoid

/-- A real-valued function `f : X → ℝ` on a PL `n`-manifold `X` is piecewise linear if it is
continuous and its representation in the chart at each point is PL on the chart target. -/
def IsPLFun (n : ℕ) {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℝ) X]
    (f : X → ℝ) : Prop :=
  Continuous f ∧
  ∀ x : X, IsPLOn (fun v : Fin n → ℝ => f ((chartAt (Fin n → ℝ) x).symm v))
    (chartAt (Fin n → ℝ) x).target

/-- A PL good open cover of a PL `n`-manifold `X` is a locally finite open cover `{U_i}`
such that every nonempty finite intersection of sets in the cover is either empty or
PL-isomorphic to `ℝ^n`. -/
def IsPLGoodOpenCover (n : ℕ) {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℝ) X]
    {ι : Type*} (U : ι → Set X) : Prop :=
  ∃ hopen : ∀ i, IsOpen (U i),
    (⋃ i, U i = Set.univ) ∧
    LocallyFinite U ∧
    ∀ s : Finset ι, s.Nonempty →
      (⋂ i ∈ s, U i) = ∅ ∨
      Nonempty (Structomorph (plGroupoid n)
        (⟨⋂ i ∈ s, U i, isOpen_biInter_finset fun i _ => hopen i⟩ : TopologicalSpace.Opens X)
        (Fin n → ℝ))

/-- A PL partition of unity on a PL `n`-manifold `X` subordinate to an open cover `U` is a
family of nonnegative PL functions `f_i : X → ℝ` whose supports satisfy `tsupport (f i) ⊆ U i`,
form a locally finite family, and satisfy `∑ᶠ i, f i x = 1` for every `x : X`. -/
def IsPLPartitionOfUnity (n : ℕ) {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℝ) X]
    {ι : Type*} (U : ι → Set X) (f : ι → X → ℝ) : Prop :=
  (∀ i, IsPLFun n (f i)) ∧
  (∀ i x, 0 ≤ f i x) ∧
  (∀ i, tsupport (f i) ⊆ U i) ∧
  LocallyFinite (fun i => tsupport (f i)) ∧
  (∀ x, ∑ᶠ i, f i x = 1)

universe u v

/-- Every PL manifold admits a PL good open cover, and every open cover of a PL manifold admits
a subordinate PL partition of unity. -/
theorem main :
    (∀ (n : ℕ) (X : Type u) [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
      [ChartedSpace (Fin n → ℝ) X] [HasGroupoid X (plGroupoid n)],
      ∃ (ι : Type u) (U : ι → Set X), IsPLGoodOpenCover n U) ∧
    (∀ (n : ℕ) (X : Type u) [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
      [ChartedSpace (Fin n → ℝ) X] [HasGroupoid X (plGroupoid n)]
      (ι : Type v) (U : ι → Set X),
      (∀ i, IsOpen (U i)) → (⋃ i, U i = Set.univ) →
      ∃ f : ι → X → ℝ, IsPLPartitionOfUnity n U f) := by
  sorry

end OMA.S_mo_185623
