import OMAStatements.S_mo_185623

open Set Filter Topology TopologicalSpace OpenPartialHomeomorph Manifold
open OMA.S_mo_185623

namespace OMA.P_mo_185623

/-! ### Section 1: Basic PL calculus on Euclidean spaces and PL manifolds -/

lemma isClosedPolyhedron_univ {m : ℕ} :
    IsClosedPolyhedron (Set.univ : Set (Fin m → ℝ)) :=
  ⟨0, Fin.elim0, Fin.elim0, by simp⟩

lemma isClosedPolyhedron_halfspace {m : ℕ} (l : (Fin m → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) :
    IsClosedPolyhedron {x : Fin m → ℝ | l x ≤ c} :=
  ⟨1, fun _ => l, fun _ => c, by ext x; simp⟩

lemma isClosedPolyhedron_isClosed {m : ℕ} {P : Set (Fin m → ℝ)} (hP : IsClosedPolyhedron P) :
    IsClosed P := by
  obtain ⟨k, l, c, rfl⟩ := hP
  exact isClosed_iInter fun j =>
    isClosed_le (LinearMap.continuous_of_finiteDimensional (l j)) continuous_const

lemma isClosedPolyhedron_inter {m : ℕ} {P Q : Set (Fin m → ℝ)}
    (hP : IsClosedPolyhedron P) (hQ : IsClosedPolyhedron Q) :
    IsClosedPolyhedron (P ∩ Q) := by
  obtain ⟨k₁, l₁, c₁, rfl⟩ := hP
  obtain ⟨k₂, l₂, c₂, rfl⟩ := hQ
  refine ⟨k₁ + k₂, Fin.addCases l₁ l₂, Fin.addCases c₁ c₂, ?_⟩
  ext y
  simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩ j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa using h1 i
    · simpa using h2 i
  · intro h
    exact ⟨fun i => by simpa using h (Fin.castAdd k₂ i),
      fun i => by simpa using h (Fin.natAdd k₁ i)⟩

lemma isClosedPolyhedron_biInter {m : ℕ} {ι : Type*} (s : Finset ι)
    (P : ι → Set (Fin m → ℝ)) (hP : ∀ i ∈ s, IsClosedPolyhedron (P i)) :
    IsClosedPolyhedron (⋂ i ∈ s, P i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using isClosedPolyhedron_univ (m := m)
  | @insert a t ha ih =>
    have h1 : (⋂ i ∈ insert a t, P i) = P a ∩ ⋂ i ∈ t, P i := by
      ext x; simp
    rw [h1]
    exact isClosedPolyhedron_inter (hP a (Finset.mem_insert_self a t))
      (ih fun i hi => hP i (Finset.mem_insert_of_mem hi))

lemma isClosedPolyhedron_preimage_affine {m d : ℕ}
    (A : (Fin m → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) {Q : Set (Fin d → ℝ)}
    (hQ : IsClosedPolyhedron Q) :
    IsClosedPolyhedron (A ⁻¹' Q) := by
  obtain ⟨k, l, c, rfl⟩ := hQ
  refine ⟨k, fun j => (l j).comp A.linear, fun j => c j - l j (A 0), ?_⟩
  ext y
  simp only [mem_preimage, mem_iInter, mem_ofPred_eq, LinearMap.comp_apply]
  refine forall_congr' fun j => ?_
  have hAy : A y = A.linear y + A 0 := by
    have := A.map_vadd 0 y
    simp only [vadd_eq_add, add_zero] at this
    simpa [add_comm] using this
  rw [hAy, map_add]
  constructor <;> intro h <;> linarith

lemma isClosedPolyhedron_closedBall {m : ℕ} (x : Fin m → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    IsClosedPolyhedron (Metric.closedBall x r) := by
  refine ⟨m + m, Fin.addCases (fun i => LinearMap.proj i) (fun i => -LinearMap.proj i),
    Fin.addCases (fun i => x i + r) (fun i => -(x i - r)), ?_⟩
  ext y
  simp only [Metric.mem_closedBall, dist_pi_le_iff hr, Real.dist_eq, abs_sub_le_iff,
    mem_iInter, mem_ofPred_eq]
  constructor
  · intro hy j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.addCases_left, LinearMap.proj_apply]
      linarith [(hy i).1]
    · simp only [Fin.addCases_right, LinearMap.neg_apply, LinearMap.proj_apply]
      linarith [(hy i).2]
  · intro hy i
    have h1 := hy (Fin.castAdd m i)
    have h2 := hy (Fin.natAdd m i)
    simp only [Fin.addCases_left, Fin.addCases_right, LinearMap.proj_apply,
      LinearMap.neg_apply] at h1 h2
    constructor <;> linarith

lemma isPLOn_continuousAt {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin m → ℝ) → E} {U : Set (Fin m → ℝ)} (hf : IsPLOn f U) {x : Fin m → ℝ} (hx : x ∈ U) :
    ContinuousAt f x := by
  classical
  obtain ⟨r, P, A, hPpoly, hPnhds, _, hPeq⟩ := hf x hx
  rw [ContinuousAt, Filter.tendsto_def]
  intro W hW
  have h1 : ∀ a : Fin r, (if x ∈ P a then A a ⁻¹' W else (P a)ᶜ) ∈ nhds x := by
    intro a
    by_cases hxa : x ∈ P a
    · rw [if_pos hxa]
      have hAx : A a x = f x := (hPeq a hxa).symm
      exact (AffineMap.continuous_of_finiteDimensional (A a)).continuousAt.preimage_mem_nhds
        (hAx.symm ▸ hW)
    · rw [if_neg hxa]
      exact (isClosedPolyhedron_isClosed (hPpoly a)).isOpen_compl.mem_nhds hxa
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

lemma isPLOn_continuousOn {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin m → ℝ) → E} {U : Set (Fin m → ℝ)} (hf : IsPLOn f U) :
    ContinuousOn f U :=
  fun _ hx => (isPLOn_continuousAt hf hx).continuousWithinAt

lemma isPLOn_mono {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : (Fin m → ℝ) → E} {U V : Set (Fin m → ℝ)} (hf : IsPLOn f U)
    (hVU : V ⊆ U) (hV : IsOpen V) : IsPLOn f V := by
  intro x hx
  obtain ⟨r, P, A, hPpoly, hPnhds, _, hPeq⟩ := hf x (hVU hx)
  obtain ⟨ε, hεpos, hεsub⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hx)
  let C : Set (Fin m → ℝ) := Metric.closedBall x (ε / 2)
  have hCsub : C ⊆ V := (Metric.closedBall_subset_ball (half_lt_self hεpos)).trans hεsub
  have hCnhds : C ∈ nhds x := Metric.closedBall_mem_nhds x (half_pos hεpos)
  have hCpoly : IsClosedPolyhedron C := isClosedPolyhedron_closedBall x (le_of_lt (half_pos hεpos))
  refine ⟨r, fun j => C ∩ P j, A,
    fun j => isClosedPolyhedron_inter hCpoly (hPpoly j),
    ?_, fun j => Set.inter_subset_left.trans hCsub,
    fun j => (hPeq j).mono Set.inter_subset_right⟩
  refine Filter.mem_of_superset (Filter.inter_mem hCnhds hPnhds) fun y hy => ?_
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy.2
  exact Set.mem_iUnion.mpr ⟨j, hy.1, hj⟩

lemma isPLOn_congr {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f g : (Fin m → ℝ) → E} {U : Set (Fin m → ℝ)} (hf : IsPLOn f U) (hfg : Set.EqOn g f U) :
    IsPLOn g U := by
  intro x hx
  obtain ⟨r, P, A, hPpoly, hPnhds, hPsub, hPeq⟩ := hf x hx
  exact ⟨r, P, A, hPpoly, hPnhds, hPsub,
    fun j y hy => (hfg (hPsub j hy)).trans (hPeq j hy)⟩

lemma isPLOn_of_open_cover {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : (Fin m → ℝ) → E} {U : Set (Fin m → ℝ)}
    (h : ∀ x ∈ U, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsPLOn f V) :
    IsPLOn f U := by
  intro x hx
  obtain ⟨V, _, hxV, hVU, hfV⟩ := h x hx
  obtain ⟨r, P, A, hPpoly, hPnhds, hPsub, hPeq⟩ := hfV x hxV
  exact ⟨r, P, A, hPpoly, hPnhds, fun j => (hPsub j).trans hVU, hPeq⟩

lemma isPLOn_affine {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : (Fin m → ℝ) →ᵃ[ℝ] E) {U : Set (Fin m → ℝ)} (hU : IsOpen U) :
    IsPLOn A U := by
  intro x hx
  obtain ⟨ε, hεpos, hεsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  refine ⟨1, fun _ => Metric.closedBall x (ε / 2), fun _ => A,
    fun _ => isClosedPolyhedron_closedBall x (le_of_lt (half_pos hεpos)),
    ?_, fun _ => (Metric.closedBall_subset_ball (half_lt_self hεpos)).trans hεsub,
    fun _ _ _ => rfl⟩
  rw [Set.iUnion_const]
  exact Metric.closedBall_mem_nhds x (half_pos hεpos)

lemma isPLOn_const {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : E) {U : Set (Fin m → ℝ)} (hU : IsOpen U) :
    IsPLOn (fun _ : Fin m → ℝ => c) U :=
  isPLOn_affine (AffineMap.const ℝ (Fin m → ℝ) c) hU

lemma isPLOn_comp_affine_left {m : ℕ} {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {f : (Fin m → ℝ) → E} {U : Set (Fin m → ℝ)} (B : E →ᵃ[ℝ] F) (hf : IsPLOn f U) :
    IsPLOn (fun x => B (f x)) U := by
  intro x hx
  obtain ⟨r, P, A, hPpoly, hPnhds, hPsub, hPeq⟩ := hf x hx
  exact ⟨r, P, fun j => B.comp (A j), hPpoly, hPnhds, hPsub,
    fun j y hy => by simp only [AffineMap.coe_comp, Function.comp_apply, hPeq j hy]⟩

lemma isPLOn_comp {m d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : (Fin m → ℝ) → (Fin d → ℝ)} {g : (Fin d → ℝ) → E}
    {U : Set (Fin m → ℝ)} {V : Set (Fin d → ℝ)}
    (hf : IsPLOn f U) (hg : IsPLOn g V) (hU : IsOpen U)
    (hmaps : Set.MapsTo f U V) :
    IsPLOn (g ∘ f) U := by
  intro x hx
  obtain ⟨r₁, P, A, hPpoly, hPnhds, hPsub, hPeq⟩ := hf x hx
  obtain ⟨r₂, Q, B, hQpoly, hQnhds, _, hQeq⟩ := hg (f x) (hmaps hx)
  have hfcont : ContinuousAt f x := isPLOn_continuousAt hf hx
  have hnhds : U ∩ f ⁻¹' (⋃ b, Q b) ∈ nhds x :=
    Filter.inter_mem (hU.mem_nhds hx) (hfcont.preimage_mem_nhds hQnhds)
  obtain ⟨ε, hεpos, hεsub⟩ := Metric.mem_nhds_iff.mp hnhds
  let C : Set (Fin m → ℝ) := Metric.closedBall x (ε / 2)
  have hCsub : C ⊆ U ∩ f ⁻¹' (⋃ b, Q b) :=
    (Metric.closedBall_subset_ball (half_lt_self hεpos)).trans hεsub
  have hCnhds : C ∈ nhds x := Metric.closedBall_mem_nhds x (half_pos hεpos)
  have hCpoly : IsClosedPolyhedron C := isClosedPolyhedron_closedBall x (le_of_lt (half_pos hεpos))
  let e := finProdFinEquiv (m := r₁) (n := r₂)
  refine ⟨r₁ * r₂,
    fun idx => C ∩ P (e.symm idx).1 ∩ A (e.symm idx).1 ⁻¹' Q (e.symm idx).2,
    fun idx => (B (e.symm idx).2).comp (A (e.symm idx).1),
    ?_, ?_, ?_, ?_⟩
  · intro idx
    exact isClosedPolyhedron_inter (isClosedPolyhedron_inter hCpoly (hPpoly _))
      (isClosedPolyhedron_preimage_affine _ (hQpoly _))
  · refine Filter.mem_of_superset (Filter.inter_mem hCnhds hPnhds) fun y hy => ?_
    obtain ⟨a, hya⟩ := Set.mem_iUnion.mp hy.2
    obtain ⟨b, hyb⟩ := Set.mem_iUnion.mp (hCsub hy.1).2
    refine Set.mem_iUnion.mpr ⟨e (a, b), ?_⟩
    simp only [Equiv.symm_apply_apply, mem_inter_iff, mem_preimage]
    refine ⟨⟨hy.1, hya⟩, ?_⟩
    rw [← hPeq a hya]
    exact hyb
  · intro idx y hy
    exact (hCsub hy.1.1).1
  · intro idx y hy
    simp only [Function.comp_apply, AffineMap.coe_comp]
    rw [hPeq _ hy.1.2, hQeq _ hy.2]

lemma isPLOn_prod {m : ℕ} {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {f : (Fin m → ℝ) → E} {g : (Fin m → ℝ) → F} {U : Set (Fin m → ℝ)}
    (hf : IsPLOn f U) (hg : IsPLOn g U) :
    IsPLOn (fun x => (f x, g x)) U := by
  intro x hx
  obtain ⟨r₁, P, A, hPpoly, hPnhds, hPsub, hPeq⟩ := hf x hx
  obtain ⟨r₂, Q, B, hQpoly, hQnhds, _, hQeq⟩ := hg x hx
  let e := finProdFinEquiv (m := r₁) (n := r₂)
  refine ⟨r₁ * r₂,
    fun idx => P (e.symm idx).1 ∩ Q (e.symm idx).2,
    fun idx => AffineMap.prod (A (e.symm idx).1) (B (e.symm idx).2),
    fun idx => isClosedPolyhedron_inter (hPpoly _) (hQpoly _),
    ?_, fun idx => Set.inter_subset_left.trans (hPsub _), ?_⟩
  · refine Filter.mem_of_superset (Filter.inter_mem hPnhds hQnhds) fun y hy => ?_
    obtain ⟨a, hya⟩ := Set.mem_iUnion.mp hy.1
    obtain ⟨b, hyb⟩ := Set.mem_iUnion.mp hy.2
    refine Set.mem_iUnion.mpr ⟨e (a, b), ?_⟩
    simp only [Equiv.symm_apply_apply, mem_inter_iff]
    exact ⟨hya, hyb⟩
  · intro idx y hy
    simp only [AffineMap.prod_apply]
    exact Prod.ext (hPeq _ hy.1) (hQeq _ hy.2)

lemma isPLOn_add {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f g : (Fin m → ℝ) → E} {U : Set (Fin m → ℝ)}
    (hf : IsPLOn f U) (hg : IsPLOn g U) :
    IsPLOn (fun x => f x + g x) U := by
  let addMap : (E × E) →ᵃ[ℝ] E := (LinearMap.fst ℝ E E + LinearMap.snd ℝ E E).toAffineMap
  exact isPLOn_comp_affine_left addMap (isPLOn_prod hf hg)

lemma isPLOn_neg {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : (Fin m → ℝ) → E} {U : Set (Fin m → ℝ)} (hf : IsPLOn f U) :
    IsPLOn (fun x => -f x) U :=
  isPLOn_comp_affine_left (-LinearMap.id : E →ₗ[ℝ] E).toAffineMap hf

lemma isPLOn_sub {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f g : (Fin m → ℝ) → E} {U : Set (Fin m → ℝ)}
    (hf : IsPLOn f U) (hg : IsPLOn g U) :
    IsPLOn (fun x => f x - g x) U := by
  simpa only [sub_eq_add_neg] using isPLOn_add hf (isPLOn_neg hg)

lemma isPLOn_smul_const {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : ℝ) {f : (Fin m → ℝ) → E} {U : Set (Fin m → ℝ)} (hf : IsPLOn f U) :
    IsPLOn (fun x => c • f x) U :=
  isPLOn_comp_affine_left (c • (LinearMap.id : E →ₗ[ℝ] E)).toAffineMap hf

lemma isPLOn_max {m : ℕ} {f g : (Fin m → ℝ) → ℝ} {U : Set (Fin m → ℝ)}
    (hf : IsPLOn f U) (hg : IsPLOn g U) :
    IsPLOn (fun x => max (f x) (g x)) U := by
  intro x hx
  obtain ⟨r₁, P, A, hPpoly, hPnhds, hPsub, hPeq⟩ := hf x hx
  obtain ⟨r₂, Q, B, hQpoly, hQnhds, _, hQeq⟩ := hg x hx
  let e1 := finProdFinEquiv (m := r₁) (n := r₂)
  let e2 := finProdFinEquiv (m := r₁ * r₂) (n := 2)
  have hAffEq : ∀ (M : (Fin m → ℝ) →ᵃ[ℝ] ℝ) (y : Fin m → ℝ), M y = M.linear y + M 0 := by
    intro M y
    have := M.map_vadd 0 y
    simp only [vadd_eq_add, add_zero] at this
    simpa [add_comm] using this
  let piece : Fin (r₁ * r₂ * 2) → Set (Fin m → ℝ) := fun idx =>
    let ab := e1.symm (e2.symm idx).1
    let side := (e2.symm idx).2
    if side = 0 then
      P ab.1 ∩ Q ab.2 ∩ {y | (A ab.1).linear y - (B ab.2).linear y ≤ B ab.2 0 - A ab.1 0}
    else
      P ab.1 ∩ Q ab.2 ∩ {y | (B ab.2).linear y - (A ab.1).linear y ≤ A ab.1 0 - B ab.2 0}
  let aff : Fin (r₁ * r₂ * 2) → (Fin m → ℝ) →ᵃ[ℝ] ℝ := fun idx =>
    let ab := e1.symm (e2.symm idx).1
    let side := (e2.symm idx).2
    if side = 0 then B ab.2 else A ab.1
  refine ⟨r₁ * r₂ * 2, piece, aff, ?_, ?_, ?_, ?_⟩
  · intro idx
    dsimp only [piece]
    split_ifs
    · refine isClosedPolyhedron_inter (isClosedPolyhedron_inter (hPpoly _) (hQpoly _)) ?_
      simpa [LinearMap.sub_apply] using
        isClosedPolyhedron_halfspace ((A (e1.symm (e2.symm idx).1).1).linear -
          (B (e1.symm (e2.symm idx).1).2).linear)
          (B (e1.symm (e2.symm idx).1).2 0 - A (e1.symm (e2.symm idx).1).1 0)
    · refine isClosedPolyhedron_inter (isClosedPolyhedron_inter (hPpoly _) (hQpoly _)) ?_
      simpa [LinearMap.sub_apply] using
        isClosedPolyhedron_halfspace ((B (e1.symm (e2.symm idx).1).2).linear -
          (A (e1.symm (e2.symm idx).1).1).linear)
          (A (e1.symm (e2.symm idx).1).1 0 - B (e1.symm (e2.symm idx).1).2 0)
  · refine Filter.mem_of_superset (Filter.inter_mem hPnhds hQnhds) fun y hy => ?_
    obtain ⟨a, hya⟩ := Set.mem_iUnion.mp hy.1
    obtain ⟨b, hyb⟩ := Set.mem_iUnion.mp hy.2
    by_cases hle : A a y ≤ B b y
    · refine Set.mem_iUnion.mpr ⟨e2 (e1 (a, b), 0), ?_⟩
      simp only [piece, Equiv.symm_apply_apply, ↓reduceIte, mem_inter_iff, mem_ofPred_eq]
      refine ⟨⟨hya, hyb⟩, ?_⟩
      have h1 := hAffEq (A a) y
      have h2 := hAffEq (B b) y
      linarith
    · refine Set.mem_iUnion.mpr ⟨e2 (e1 (a, b), 1), ?_⟩
      simp only [piece, Equiv.symm_apply_apply, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
        ↓reduceIte, mem_inter_iff, mem_ofPred_eq]
      refine ⟨⟨hya, hyb⟩, ?_⟩
      have h1 := hAffEq (A a) y
      have h2 := hAffEq (B b) y
      linarith
  · intro idx y hy
    dsimp only [piece] at hy
    split_ifs at hy <;> exact hPsub _ hy.1.1
  · intro idx y hy
    dsimp only [piece, aff] at hy ⊢
    split_ifs at hy ⊢
    · rw [hPeq _ hy.1.1, hQeq _ hy.1.2]
      have h1 := hAffEq (A (e1.symm (e2.symm idx).1).1) y
      have h2 := hAffEq (B (e1.symm (e2.symm idx).1).2) y
      have h3 : A (e1.symm (e2.symm idx).1).1 y ≤ B (e1.symm (e2.symm idx).1).2 y := by
        have := hy.2; simp only [mem_ofPred_eq] at this; linarith
      exact max_eq_right h3
    · rw [hPeq _ hy.1.1, hQeq _ hy.1.2]
      have h1 := hAffEq (A (e1.symm (e2.symm idx).1).1) y
      have h2 := hAffEq (B (e1.symm (e2.symm idx).1).2) y
      have h3 : B (e1.symm (e2.symm idx).1).2 y ≤ A (e1.symm (e2.symm idx).1).1 y := by
        have := hy.2; simp only [mem_ofPred_eq] at this; linarith
      exact max_eq_left h3

lemma isPLOn_min {m : ℕ} {f g : (Fin m → ℝ) → ℝ} {U : Set (Fin m → ℝ)}
    (hf : IsPLOn f U) (hg : IsPLOn g U) :
    IsPLOn (fun x => min (f x) (g x)) U := by
  have h : (fun x => min (f x) (g x)) = fun x => -max (-f x) (-g x) := by
    ext x
    rcases le_total (f x) (g x) with hfg | hgf
    · rw [min_eq_left hfg, max_eq_left (neg_le_neg hfg), neg_neg]
    · rw [min_eq_right hgf, max_eq_right (neg_le_neg hgf), neg_neg]
  rw [h]
  exact isPLOn_neg (isPLOn_max (isPLOn_neg hf) (isPLOn_neg hg))

lemma isPLOn_finset_sum {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ι : Type*} (s : Finset ι) {f : ι → (Fin m → ℝ) → E} {U : Set (Fin m → ℝ)}
    (hU : IsOpen U) (hf : ∀ i ∈ s, IsPLOn (f i) U) :
    IsPLOn (fun x => ∑ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using isPLOn_const (0 : E) hU
  | @insert a t ha ih =>
    have hEq : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hEq]
    exact isPLOn_add (hf a (Finset.mem_insert_self a t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isPLOn_finset_fold_max {m : ℕ} {ι : Type*} (s : Finset ι) (b : ℝ)
    {f : ι → (Fin m → ℝ) → ℝ} {U : Set (Fin m → ℝ)}
    (hU : IsOpen U) (hf : ∀ i ∈ s, IsPLOn (f i) U) :
    IsPLOn (fun x => s.fold max b (fun i => f i x)) U := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using isPLOn_const b hU
  | @insert a t ha ih =>
    have hEq : (fun x => (insert a t).fold max b (fun i => f i x)) =
        fun x => max (f a x) (t.fold max b (fun i => f i x)) := by
      ext x; exact Finset.fold_insert ha
    rw [hEq]
    exact isPLOn_max (hf a (Finset.mem_insert_self a t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

instance instClosedUnderRestriction_plGroupoid (n : ℕ) :
    ClosedUnderRestriction (plGroupoid n) where
  closedUnderRestriction := by
    intro e he s hs
    have he1 : IsPLOn e e.source := he.1
    have he2 : IsPLOn e.symm e.target := he.2
    refine ⟨?_, ?_⟩
    · change IsPLOn e (e.source ∩ interior s)
      exact isPLOn_mono he1 Set.inter_subset_left (e.open_source.inter isOpen_interior)
    · change IsPLOn e.symm (e.target ∩ e.symm ⁻¹' interior s)
      exact isPLOn_mono he2 Set.inter_subset_left
        (e.continuousOn_invFun.isOpen_inter_preimage e.open_target isOpen_interior)

lemma isPLFun_iff_local {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℝ) X] [HasGroupoid X (plGroupoid n)] {f : X → ℝ} :
    IsPLFun n f ↔
      ∀ x : X, ∃ V : Set (Fin n → ℝ), IsOpen V ∧ chartAt (Fin n → ℝ) x x ∈ V ∧
        V ⊆ (chartAt (Fin n → ℝ) x).target ∧
        IsPLOn (fun v => f ((chartAt (Fin n → ℝ) x).symm v)) V := by
  constructor
  · intro hf x
    exact ⟨(chartAt (Fin n → ℝ) x).target, (chartAt (Fin n → ℝ) x).open_target,
      (chartAt (Fin n → ℝ) x).map_source (mem_chart_source _ x), Set.Subset.rfl, hf.2 x⟩
  · intro hloc
    have htarget : ∀ x : X,
        IsPLOn (fun v => f ((chartAt (Fin n → ℝ) x).symm v)) (chartAt (Fin n → ℝ) x).target := by
      intro x
      refine isPLOn_of_open_cover fun v hv => ?_
      let y := (chartAt (Fin n → ℝ) x).symm v
      have hy_src : y ∈ (chartAt (Fin n → ℝ) x).source :=
        (chartAt (Fin n → ℝ) x).map_target hv
      obtain ⟨V, hVopen, hyV, hVsub, hfV⟩ := hloc y
      let e := (chartAt (Fin n → ℝ) x).symm ≫ₕ chartAt (Fin n → ℝ) y
      have he_mem : e ∈ plGroupoid n :=
        (plGroupoid n).compatible (chart_mem_atlas _ x) (chart_mem_atlas _ y)
      have hv_esrc : v ∈ e.source := ⟨hv, mem_chart_source _ y⟩
      have he_v : e v = chartAt (Fin n → ℝ) y y := rfl
      let W := e.source ∩ e ⁻¹' V
      have hWopen : IsOpen W :=
        e.continuousOn_toFun.isOpen_inter_preimage e.open_source hVopen
      have hvW : v ∈ W := ⟨hv_esrc, by simpa [he_v] using hyV⟩
      have hWsub : W ⊆ (chartAt (Fin n → ℝ) x).target :=
        Set.inter_subset_left.trans Set.inter_subset_left
      refine ⟨W, hWopen, hvW, hWsub, ?_⟩
      have heW : IsPLOn e W := isPLOn_mono he_mem.1 Set.inter_subset_left hWopen
      have hcomp : IsPLOn ((fun u => f ((chartAt (Fin n → ℝ) y).symm u)) ∘ e) W :=
        isPLOn_comp heW hfV hWopen Set.inter_subset_right
      refine isPLOn_congr hcomp fun w hw => ?_
      simp only [Function.comp_apply, e, OpenPartialHomeomorph.trans_apply]
      have hw_ysrc : (chartAt (Fin n → ℝ) x).symm w ∈ (chartAt (Fin n → ℝ) y).source := hw.1.2
      rw [(chartAt (Fin n → ℝ) y).left_inv hw_ysrc]
    refine ⟨?_, htarget⟩
    rw [continuous_iff_continuousAt]
    intro x
    have hcont_chart : ContinuousAt (fun v => f ((chartAt (Fin n → ℝ) x).symm v))
        (chartAt (Fin n → ℝ) x x) :=
      isPLOn_continuousAt (htarget x)
        ((chartAt (Fin n → ℝ) x).map_source (mem_chart_source _ x))
    have hcomp := hcont_chart.comp ((chartAt (Fin n → ℝ) x).continuousAt (mem_chart_source _ x))
    refine hcomp.congr ?_
    filter_upwards [(chartAt (Fin n → ℝ) x).open_source.mem_nhds (mem_chart_source _ x)] with y hy
    simp only [Function.comp_apply, (chartAt (Fin n → ℝ) x).left_inv hy]

lemma isPLFun_of_eventuallyEq {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℝ) X] [HasGroupoid X (plGroupoid n)] {f : X → ℝ}
    (h : ∀ x : X, ∃ g : X → ℝ, IsPLFun n g ∧ f =ᶠ[nhds x] g) :
    IsPLFun n f := by
  rw [isPLFun_iff_local]
  intro x
  obtain ⟨g, hg, hfg⟩ := h x
  obtain ⟨U, hUsub, hUopen, hxU⟩ := mem_nhds_iff.mp hfg
  let W := (chartAt (Fin n → ℝ) x).target ∩ (chartAt (Fin n → ℝ) x).symm ⁻¹' U
  have hWopen : IsOpen W :=
    (chartAt (Fin n → ℝ) x).continuousOn_invFun.isOpen_inter_preimage
      (chartAt (Fin n → ℝ) x).open_target hUopen
  have hxW : chartAt (Fin n → ℝ) x x ∈ W := by
    refine ⟨(chartAt (Fin n → ℝ) x).map_source (mem_chart_source _ x), ?_⟩
    simp only [mem_preimage, (chartAt (Fin n → ℝ) x).left_inv (mem_chart_source _ x)]
    exact hxU
  refine ⟨W, hWopen, hxW, Set.inter_subset_left, ?_⟩
  refine isPLOn_congr (isPLOn_mono (hg.2 x) Set.inter_subset_left hWopen) fun v hv => ?_
  exact hUsub hv.2

lemma isPLFun_const {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℝ) X] (c : ℝ) :
    IsPLFun n (fun _ : X => c) :=
  ⟨continuous_const, fun x => isPLOn_const c (chartAt (Fin n → ℝ) x).open_target⟩

lemma isPLFun_add {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℝ) X] {f g : X → ℝ} (hf : IsPLFun n f) (hg : IsPLFun n g) :
    IsPLFun n (fun x => f x + g x) :=
  ⟨hf.1.add hg.1, fun x => isPLOn_add (hf.2 x) (hg.2 x)⟩

lemma isPLFun_sub {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℝ) X] {f g : X → ℝ} (hf : IsPLFun n f) (hg : IsPLFun n g) :
    IsPLFun n (fun x => f x - g x) :=
  ⟨hf.1.sub hg.1, fun x => isPLOn_sub (hf.2 x) (hg.2 x)⟩

lemma isPLFun_max {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℝ) X] {f g : X → ℝ} (hf : IsPLFun n f) (hg : IsPLFun n g) :
    IsPLFun n (fun x => max (f x) (g x)) :=
  ⟨hf.1.max hg.1, fun x => isPLOn_max (hf.2 x) (hg.2 x)⟩

lemma isPLFun_smul_const {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℝ) X] (c : ℝ) {f : X → ℝ} (hf : IsPLFun n f) :
    IsPLFun n (fun x => c * f x) :=
  ⟨continuous_const.mul hf.1, fun x => by
    simpa [smul_eq_mul] using isPLOn_smul_const c (hf.2 x)⟩

lemma isPLFun_finset_fold_max {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℝ) X] {ι : Type*} (s : Finset ι) (b : ℝ)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, IsPLFun n (f i)) :
    IsPLFun n (fun x => s.fold max b (fun i => f i x)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isPLFun_const b
  | @insert a t ha ih =>
    have hEq : (fun x => (insert a t).fold max b (fun i => f i x)) =
        fun x => max (f a x) (t.fold max b (fun i => f i x)) := by
      ext x; exact Finset.fold_insert ha
    rw [hEq]
    exact isPLFun_max (hf a (Finset.mem_insert_self a t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ### Section 2: Connected components and sigma-compactness -/

lemma locallyConnectedSpace_of_chartedSpace_rn {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℝ) X] : LocallyConnectedSpace X := by
  refine locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr fun x s hs => ?_
  let e := chartAt (Fin n → ℝ) x
  have hx : x ∈ e.source := mem_chart_source _ x
  have h1 : e.target ∩ e.symm ⁻¹' s ∈ nhds (e x) := by
    refine Filter.inter_mem (e.open_target.mem_nhds (e.map_source hx)) ?_
    have hcont : ContinuousAt e.symm (e x) := e.symm.continuousAt (e.map_source hx)
    exact hcont.preimage_mem_nhds (by simpa [e.left_inv hx] using hs)
  obtain ⟨ε, hεpos, hεsub⟩ := Metric.mem_nhds_iff.mp h1
  let B := Metric.ball (e x) ε
  have hBopen : IsOpen B := Metric.isOpen_ball
  have hBconn : IsConnected B := (convex_ball (e x) ε).isConnected (Metric.nonempty_ball.mpr hεpos)
  have hBsub_t : B ⊆ e.target := hεsub.trans Set.inter_subset_left
  have hBsub_s : B ⊆ e.symm ⁻¹' s := hεsub.trans Set.inter_subset_right
  have hEq : e.symm '' B = e.source ∩ e ⁻¹' B := by
    ext y
    constructor
    · rintro ⟨v, hvB, rfl⟩
      exact ⟨e.map_target (hBsub_t hvB), by simpa [e.right_inv (hBsub_t hvB)] using hvB⟩
    · rintro ⟨hy, hyv⟩
      exact ⟨e y, hyv, e.left_inv hy⟩
  refine ⟨e.symm '' B, ?_, ?_, ?_, ?_⟩
  · rintro y ⟨v, hvB, rfl⟩
    exact hBsub_s hvB
  · rw [hEq]
    exact e.continuousOn_toFun.isOpen_inter_preimage e.open_source hBopen
  · exact ⟨e x, Metric.mem_ball_self hεpos, e.left_inv hx⟩
  · exact hBconn.image e.symm (e.continuousOn_invFun.mono hBsub_t)

lemma sigmaCompactSpace_of_connected_paracompact {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] [ParacompactSpace Y] [LocallyCompactSpace Y] [ConnectedSpace Y] :
    SigmaCompactSpace Y := by
  classical
  have : Nonempty Y := ConnectedSpace.toNonempty
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have hcov : ∀ y : Y, ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ IsCompact (closure V) := by
    intro y
    obtain ⟨K, hKcomp, hKnhds⟩ := exists_compact_mem_nhds y
    obtain ⟨V, hVK, hVopen, hyV⟩ := mem_nhds_iff.mp hKnhds
    exact ⟨V, hVopen, hyV, hKcomp.of_isClosed_subset isClosed_closure
      (closure_minimal hVK hKcomp.isClosed)⟩
  choose V hVopen hyV hVcomp using hcov
  have hVcov : ⋃ y, V y = Set.univ :=
    Set.iUnion_eq_univ_iff.mpr fun y => ⟨y, hyV y⟩
  obtain ⟨W, hWopen, hWcov, hWlf, hWV⟩ := precise_refinement V hVopen hVcov
  have hWcomp : ∀ y, IsCompact (closure (W y)) := fun y =>
    (hVcomp y).of_isClosed_subset isClosed_closure (closure_mono (hWV y))
  have hWclf : LocallyFinite (fun y => closure (W y)) := hWlf.closure
  let K : ℕ → Set Y := Nat.rec {y₀} (fun _ prev =>
    ⋃ (y : Y) (_ : (closure (W y) ∩ prev).Nonempty), closure (W y))
  have hKcomp : ∀ m, IsCompact (K m) := by
    intro m
    induction m with
    | zero => exact isCompact_singleton
    | succ m ih =>
      have hfin : {y : Y | (closure (W y) ∩ K m).Nonempty}.Finite := by
        have hopen : ∀ x ∈ K m, ∃ U ∈ nhds x, {y | (closure (W y) ∩ U).Nonempty}.Finite :=
          fun x _ => hWclf x
        choose U hUnhds hUfin using hopen
        obtain ⟨t, ht⟩ := ih.elim_nhds_subcover' U hUnhds
        refine (t.finite_toSet.biUnion fun x _ => hUfin x.1 x.2).subset fun y hy => ?_
        obtain ⟨z, hzW, hzK⟩ := hy
        obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp (ht hzK)
        exact Set.mem_iUnion₂.mpr ⟨x, hx, ⟨z, hzW, hzx⟩⟩
      change IsCompact (⋃ (y : Y) (_ : (closure (W y) ∩ K m).Nonempty), closure (W y))
      exact hfin.isCompact_biUnion fun y _ => hWcomp y
  have hKsub : ∀ m, K m ⊆ K (m + 1) := by
    intro m z hz
    obtain ⟨y, hyW⟩ := Set.iUnion_eq_univ_iff.mp hWcov z
    exact Set.mem_iUnion₂.mpr ⟨y, ⟨z, subset_closure hyW, hz⟩, subset_closure hyW⟩
  let S : Set Y := ⋃ m, K m
  have hSopen : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro z hz
    obtain ⟨m, hzm⟩ := Set.mem_iUnion.mp hz
    obtain ⟨y, hyW⟩ := Set.iUnion_eq_univ_iff.mp hWcov z
    refine ⟨W y, ?_, hWopen y, hyW⟩
    intro w hw
    exact Set.mem_iUnion.mpr ⟨m + 1,
      Set.mem_iUnion₂.mpr ⟨y, ⟨z, subset_closure hyW, hzm⟩, subset_closure hw⟩⟩
  have hSclosed : IsClosed S := by
    rw [← closure_subset_iff_isClosed]
    intro z hz
    obtain ⟨y, hyW⟩ := Set.iUnion_eq_univ_iff.mp hWcov z
    obtain ⟨w, hwW, hwS⟩ := mem_closure_iff.mp hz (W y) (hWopen y) hyW
    obtain ⟨m, hwm⟩ := Set.mem_iUnion.mp hwS
    exact Set.mem_iUnion.mpr ⟨m + 1,
      Set.mem_iUnion₂.mpr ⟨y, ⟨w, subset_closure hwW, hwm⟩, subset_closure hyW⟩⟩
  have hSnonempty : S.Nonempty := ⟨y₀, Set.mem_iUnion.mpr ⟨0, Set.mem_singleton y₀⟩⟩
  have hSuniv : S = Set.univ :=
    IsClopen.eq_univ ⟨hSclosed, hSopen⟩ hSnonempty
  exact ⟨⟨K, hKcomp, hSuniv⟩⟩

/-! ### Section 3: PL bump functions and PL partitions of unity -/

noncomputable def plBoxNorm {n : ℕ} (c x : Fin n → ℝ) : ℝ :=
  Finset.univ.fold max (0 : ℝ) (fun i => max (x i - c i) (c i - x i))

lemma plBoxNorm_eq_dist {n : ℕ} (c x : Fin n → ℝ) :
    plBoxNorm c x = dist x c := by
  have h1 : ∀ (s : Finset (Fin n)),
      s.fold max (0 : ℝ) (fun i => max (x i - c i) (c i - x i)) =
        ((s.sup (fun i => nndist (x i) (c i)) : NNReal) : ℝ) := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert a t ha ih =>
      have hdist : max (x a - c a) (c a - x a) = (nndist (x a) (c a) : ℝ) := by
        rw [coe_nndist, Real.dist_eq, abs_eq_max_neg, neg_sub]
      rw [Finset.fold_insert ha, Finset.sup_insert, NNReal.coe_max, ih, hdist]
  rw [plBoxNorm, h1, dist_pi_def]

lemma isPLOn_plBoxNorm {n : ℕ} (c : Fin n → ℝ) {U : Set (Fin n → ℝ)} (hU : IsOpen U) :
    IsPLOn (plBoxNorm c) U := by
  refine isPLOn_finset_fold_max Finset.univ 0 hU fun i _ => ?_
  have hproj : IsPLOn (fun x : Fin n → ℝ => x i) U :=
    isPLOn_affine (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).toAffineMap hU
  have h1 : IsPLOn (fun x : Fin n → ℝ => x i - c i) U :=
    isPLOn_sub hproj (isPLOn_const (c i) hU)
  have h2 : IsPLOn (fun x : Fin n → ℝ => c i - x i) U :=
    isPLOn_sub (isPLOn_const (c i) hU) hproj
  exact isPLOn_max h1 h2

noncomputable def plBumpRn {n : ℕ} (c : Fin n → ℝ) (r R : ℝ) (x : Fin n → ℝ) : ℝ :=
  max 0 (min 1 ((R - plBoxNorm c x) / (R - r)))

lemma isPLOn_plBumpRn {n : ℕ} (c : Fin n → ℝ) (r R : ℝ) {U : Set (Fin n → ℝ)} (hU : IsOpen U) :
    IsPLOn (plBumpRn c r R) U := by
  unfold plBumpRn
  have h1 : IsPLOn (fun x => (R - r)⁻¹ * (R - plBoxNorm c x)) U :=
    isPLOn_smul_const (R - r)⁻¹ (isPLOn_sub (isPLOn_const R hU) (isPLOn_plBoxNorm c hU))
  have h2 : IsPLOn (fun x => (R - plBoxNorm c x) / (R - r)) U :=
    isPLOn_congr h1 fun x _ => by ring
  exact isPLOn_max (isPLOn_const 0 hU) (isPLOn_min (isPLOn_const 1 hU) h2)

lemma plBumpRn_mem_Icc {n : ℕ} (c : Fin n → ℝ) (r R : ℝ) (x : Fin n → ℝ) :
    plBumpRn c r R x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold plBumpRn
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma plBumpRn_eq_one {n : ℕ} (c : Fin n → ℝ) {r R : ℝ} (hrR : r < R)
    {x : Fin n → ℝ} (hx : x ∈ Metric.closedBall c r) :
    plBumpRn c r R x = 1 := by
  unfold plBumpRn
  rw [plBoxNorm_eq_dist]
  have hd : dist x c ≤ r := Metric.mem_closedBall.mp hx
  have hpos : 0 < R - r := sub_pos.mpr hrR
  have hge : 1 ≤ (R - dist x c) / (R - r) := by
    rw [one_le_div hpos]
    linarith
  rw [min_eq_left hge, max_eq_right zero_le_one]

lemma plBumpRn_support {n : ℕ} (c : Fin n → ℝ) {r R : ℝ} (hrR : r < R) :
    Function.support (plBumpRn c r R) = Metric.ball c R := by
  ext x
  simp only [Function.mem_support, plBumpRn, plBoxNorm_eq_dist, Metric.mem_ball]
  have hpos : 0 < R - r := sub_pos.mpr hrR
  constructor
  · intro hne
    by_contra hge
    push Not at hge
    have hle : (R - dist x c) / (R - r) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
    have hmin : min 1 ((R - dist x c) / (R - r)) ≤ 0 := (min_le_right _ _).trans hle
    exact hne (max_eq_left hmin)
  · intro hlt
    have hgt : 0 < (R - dist x c) / (R - r) := div_pos (by linarith) hpos
    have hmin : 0 < min 1 ((R - dist x c) / (R - r)) := lt_min zero_lt_one hgt
    exact ne_of_gt (lt_of_lt_of_le hmin (le_max_right _ _))

noncomputable def plBumpAt (n : ℕ) {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℝ) X] (x₀ : X) (r R : ℝ) (x : X) : ℝ :=
  open Classical in
  if x ∈ (chartAt (Fin n → ℝ) x₀).source then
    plBumpRn (chartAt (Fin n → ℝ) x₀ x₀) r R (chartAt (Fin n → ℝ) x₀ x)
  else 0

lemma plBumpAt_mem_Icc (n : ℕ) {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℝ) X] (x₀ : X) (r R : ℝ) (x : X) :
    plBumpAt n x₀ r R x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold plBumpAt
  split_ifs
  · exact plBumpRn_mem_Icc _ _ _ _
  · exact ⟨le_rfl, zero_le_one⟩

lemma plBumpAt_support (n : ℕ) {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℝ) X] (x₀ : X) {r R : ℝ} (hrR : r < R)
    (hsub : Metric.ball (chartAt (Fin n → ℝ) x₀ x₀) R ⊆ (chartAt (Fin n → ℝ) x₀).target) :
    Function.support (plBumpAt n x₀ r R) =
      (chartAt (Fin n → ℝ) x₀).symm '' Metric.ball (chartAt (Fin n → ℝ) x₀ x₀) R := by
  let e := chartAt (Fin n → ℝ) x₀
  ext x
  constructor
  · intro hx
    have hx_src : x ∈ e.source := by
      by_contra hns
      exact hx (by simp [plBumpAt, e, hns])
    have hne : plBumpRn (e x₀) r R (e x) ≠ 0 := by
      simpa [plBumpAt, e, hx_src] using hx
    have hball : e x ∈ Metric.ball (e x₀) R := by
      rwa [← plBumpRn_support (e x₀) hrR]
    exact ⟨e x, hball, e.left_inv hx_src⟩
  · rintro ⟨v, hvball, rfl⟩
    have hv_t : v ∈ e.target := hsub hvball
    have hsrc : e.symm v ∈ e.source := e.map_target hv_t
    simp only [Function.mem_support, plBumpAt, e, hsrc, ↓reduceIte, e.right_inv hv_t]
    rw [← Function.mem_support, plBumpRn_support (e x₀) hrR]
    exact hvball

lemma plBumpAt_tsupport_subset (n : ℕ) {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (Fin n → ℝ) X] (x₀ : X) {r R : ℝ} (hrR : r < R)
    (hsub : Metric.closedBall (chartAt (Fin n → ℝ) x₀ x₀) R ⊆ (chartAt (Fin n → ℝ) x₀).target) :
    tsupport (plBumpAt n x₀ r R) ⊆
      (chartAt (Fin n → ℝ) x₀).symm '' Metric.closedBall (chartAt (Fin n → ℝ) x₀ x₀) R := by
  let e := chartAt (Fin n → ℝ) x₀
  have hball_sub : Metric.ball (e x₀) R ⊆ e.target := Metric.ball_subset_closedBall.trans hsub
  rw [tsupport, plBumpAt_support n x₀ hrR hball_sub]
  have hcomp : IsCompact (e.symm '' Metric.closedBall (e x₀) R) :=
    (isCompact_closedBall (e x₀) R).image_of_continuousOn (e.continuousOn_invFun.mono hsub)
  exact closure_minimal (Set.image_mono Metric.ball_subset_closedBall) hcomp.isClosed

lemma plBumpAt_isPLFun (n : ℕ) {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (Fin n → ℝ) X] [HasGroupoid X (plGroupoid n)]
    (x₀ : X) {r R : ℝ} (hrR : r < R)
    (hsub : Metric.closedBall (chartAt (Fin n → ℝ) x₀ x₀) R ⊆ (chartAt (Fin n → ℝ) x₀).target) :
    IsPLFun n (plBumpAt n x₀ r R) := by
  let e := chartAt (Fin n → ℝ) x₀
  rw [isPLFun_iff_local]
  intro x
  by_cases hxs : x ∈ e.source
  · let t := (chartAt (Fin n → ℝ) x).symm ≫ₕ e
    have ht_mem : t ∈ plGroupoid n :=
      (plGroupoid n).compatible (chart_mem_atlas _ x) (chart_mem_atlas _ x₀)
    have hv_src : chartAt (Fin n → ℝ) x x ∈ t.source := by
      refine ⟨(chartAt (Fin n → ℝ) x).map_source (mem_chart_source _ x), ?_⟩
      simpa [(chartAt (Fin n → ℝ) x).left_inv (mem_chart_source _ x)] using hxs
    refine ⟨t.source, t.open_source, hv_src, Set.inter_subset_left, ?_⟩
    have hcomp : IsPLOn (plBumpRn (e x₀) r R ∘ t) t.source :=
      isPLOn_comp ht_mem.1 (isPLOn_plBumpRn (e x₀) r R isOpen_univ) t.open_source
        (fun _ _ => Set.mem_univ _)
    refine isPLOn_congr hcomp fun v hv => ?_
    have hsym_src : (chartAt (Fin n → ℝ) x).symm v ∈ e.source := hv.2
    simp only [plBumpAt, e, hsym_src, ↓reduceIte, Function.comp_apply, t,
      OpenPartialHomeomorph.trans_apply]
  · have hcomp_closed : IsClosed (e.symm '' Metric.closedBall (e x₀) R) :=
      ((isCompact_closedBall (e x₀) R).image_of_continuousOn
        (e.continuousOn_invFun.mono hsub)).isClosed
    have hx_not : x ∉ e.symm '' Metric.closedBall (e x₀) R := by
      rintro ⟨v, hv, rfl⟩
      exact hxs (e.map_target (hsub hv))
    let U := (e.symm '' Metric.closedBall (e x₀) R)ᶜ
    have hUopen : IsOpen U := hcomp_closed.isOpen_compl
    let V := (chartAt (Fin n → ℝ) x).target ∩ (chartAt (Fin n → ℝ) x).symm ⁻¹' U
    have hVopen : IsOpen V :=
      (chartAt (Fin n → ℝ) x).continuousOn_invFun.isOpen_inter_preimage
        (chartAt (Fin n → ℝ) x).open_target hUopen
    have hxV : chartAt (Fin n → ℝ) x x ∈ V := by
      refine ⟨(chartAt (Fin n → ℝ) x).map_source (mem_chart_source _ x), ?_⟩
      show (chartAt (Fin n → ℝ) x).symm (chartAt (Fin n → ℝ) x x) ∈ U
      rw [(chartAt (Fin n → ℝ) x).left_inv (mem_chart_source _ x)]
      exact hx_not
    refine ⟨V, hVopen, hxV, Set.inter_subset_left, ?_⟩
    refine isPLOn_congr (isPLOn_const (0 : ℝ) hVopen) fun v hv => ?_
    have hnt : (chartAt (Fin n → ℝ) x).symm v ∉ tsupport (plBumpAt n x₀ r R) :=
      fun hmem => hv.2 (plBumpAt_tsupport_subset n x₀ hrR hsub hmem)
    exact Function.notMem_support.mp fun hsup => hnt (subset_closure hsup)

lemma plBumpAt_eq_one (n : ℕ) {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℝ) X] (x₀ : X) {r R : ℝ} (hrR : r < R)
    {x : X} (hx : x ∈ (chartAt (Fin n → ℝ) x₀).source)
    (hball : chartAt (Fin n → ℝ) x₀ x ∈ Metric.closedBall (chartAt (Fin n → ℝ) x₀ x₀) r) :
    plBumpAt n x₀ r R x = 1 := by
  simp only [plBumpAt, hx, ↓reduceIte]
  exact plBumpRn_eq_one _ hrR hball

lemma exists_plFun_zero_one_of_isClosed {n : ℕ} {X : Type*} [TopologicalSpace X]
    [T2Space X] [SigmaCompactSpace X] [ChartedSpace (Fin n → ℝ) X]
    [HasGroupoid X (plGroupoid n)] {s t : Set X}
    (hs : IsClosed s) (ht : IsClosed t) (hd : Disjoint s t) :
    ∃ f : C(X, ℝ), IsPLFun n f ∧ Set.EqOn f 0 s ∧ Set.EqOn f 1 t ∧
      ∀ x, f x ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (Fin n → ℝ) X
  let B : ∀ x : X, ℝ → Set X := fun x R =>
    (chartAt (Fin n → ℝ) x).symm '' Metric.ball (chartAt (Fin n → ℝ) x x) R
  let p : ∀ x : X, ℝ → Prop := fun x R =>
    0 < R ∧ Metric.closedBall (chartAt (Fin n → ℝ) x x) R ⊆ (chartAt (Fin n → ℝ) x).target ∧
      (chartAt (Fin n → ℝ) x).symm '' Metric.closedBall (chartAt (Fin n → ℝ) x x) R ⊆ sᶜ
  have hB : ∀ x ∈ t, (nhds x).HasBasis (p x) (B x) := by
    intro x hxt
    let e := chartAt (Fin n → ℝ) x
    have hx : x ∈ e.source := mem_chart_source _ x
    have hxs : x ∈ sᶜ := disjoint_right.mp hd hxt
    refine ⟨fun W => ?_⟩
    constructor
    · intro hW
      have hW' : W ∩ sᶜ ∈ nhds x := Filter.inter_mem hW (hs.isOpen_compl.mem_nhds hxs)
      have h1 : e.target ∩ e.symm ⁻¹' (W ∩ sᶜ) ∈ nhds (e x) := by
        refine Filter.inter_mem (e.open_target.mem_nhds (e.map_source hx)) ?_
        have hcont : ContinuousAt e.symm (e x) := e.symm.continuousAt (e.map_source hx)
        exact hcont.preimage_mem_nhds (by simpa [e.left_inv hx] using hW')
      obtain ⟨ε, hεpos, hεsub⟩ := Metric.mem_nhds_iff.mp h1
      refine ⟨ε / 2, ⟨half_pos hεpos, ?_, ?_⟩, ?_⟩
      · exact (Metric.closedBall_subset_ball (half_lt_self hεpos)).trans
          (hεsub.trans Set.inter_subset_left)
      · rintro y ⟨v, hv, rfl⟩
        exact (hεsub (Metric.closedBall_subset_ball (half_lt_self hεpos) hv)).2.2
      · rintro y ⟨v, hv, rfl⟩
        exact (hεsub (Metric.ball_subset_ball (half_lt_self hεpos).le hv)).2.1
    · rintro ⟨R, ⟨hRpos, hRsub, _⟩, hBW⟩
      have hopen : IsOpen (B x R) := by
        have hEq : B x R = e.source ∩ e ⁻¹' Metric.ball (e x) R := by
          ext y
          constructor
          · rintro ⟨v, hv, rfl⟩
            exact ⟨e.map_target (hRsub (Metric.ball_subset_closedBall hv)), by
              show e (e.symm v) ∈ Metric.ball (e x) R
              rw [e.right_inv (hRsub (Metric.ball_subset_closedBall hv))]
              exact hv⟩
          · rintro ⟨hy, hyv⟩
            exact ⟨e y, hyv, e.left_inv hy⟩
        rw [hEq]
        exact e.continuousOn_toFun.isOpen_inter_preimage e.open_source Metric.isOpen_ball
      have hxB : x ∈ B x R := ⟨e x, Metric.mem_ball_self hRpos, e.left_inv hx⟩
      exact Filter.mem_of_superset (hopen.mem_nhds hxB) hBW
  obtain ⟨α, c, R, hα, hcov, hlf⟩ :=
    refinement_of_locallyCompact_sigmaCompact_of_nhds_basis_set ht hB
  have hBopen : ∀ a : α, IsOpen (B (c a) (R a)) := by
    intro a
    let e := chartAt (Fin n → ℝ) (c a)
    have hRsub := (hα a).2.2.1
    have hEq : B (c a) (R a) = e.source ∩ e ⁻¹' Metric.ball (e (c a)) (R a) := by
      ext y
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨e.map_target (hRsub (Metric.ball_subset_closedBall hv)), by
          show e (e.symm v) ∈ Metric.ball (e (c a)) (R a)
          rw [e.right_inv (hRsub (Metric.ball_subset_closedBall hv))]
          exact hv⟩
      · rintro ⟨hy, hyv⟩
        exact ⟨e y, hyv, e.left_inv hy⟩
    rw [hEq]
    exact e.continuousOn_toFun.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  obtain ⟨V, htV, hVclosed, hVB⟩ :=
    exists_subset_iUnion_closed_subset ht hBopen (fun x _ => hlf.point_finite x) hcov
  have hr_ex : ∀ a : α, ∃ r : ℝ, 0 < r ∧ r < R a ∧
      V a ⊆ (chartAt (Fin n → ℝ) (c a)).symm '' Metric.closedBall (chartAt (Fin n → ℝ) (c a) (c a)) r := by
    intro a
    let e := chartAt (Fin n → ℝ) (c a)
    have hRpos := (hα a).2.1
    have hRsub := (hα a).2.2.1
    have hVa_comp : IsCompact (V a) := by
      have hK : IsCompact (e.symm '' Metric.closedBall (e (c a)) (R a)) :=
        (isCompact_closedBall (e (c a)) (R a)).image_of_continuousOn
          (e.continuousOn_invFun.mono hRsub)
      exact hK.of_isClosed_subset (hVclosed a)
        ((hVB a).trans (Set.image_mono Metric.ball_subset_closedBall))
    have hVa_src : V a ⊆ e.source := fun y hy => by
      obtain ⟨v, hv, rfl⟩ := hVB a hy
      exact e.map_target (hRsub (Metric.ball_subset_closedBall hv))
    by_cases hne : (V a).Nonempty
    · have hcont : ContinuousOn (fun y => dist (e y) (e (c a))) (V a) :=
        (continuous_id.dist continuous_const).comp_continuousOn (e.continuousOn_toFun.mono hVa_src)
      obtain ⟨y_max, hy_max, hmax⟩ := hVa_comp.exists_isMaxOn hne hcont
      obtain ⟨v_max, hv_max, hv_eq⟩ := hVB a hy_max
      have hdist_lt : dist (e y_max) (e (c a)) < R a := by
        rw [← hv_eq, e.right_inv (hRsub (Metric.ball_subset_closedBall hv_max))]
        exact Metric.mem_ball.mp hv_max
      let r := (dist (e y_max) (e (c a)) + R a) / 2
      have hrpos : 0 < r := by
        have : 0 ≤ dist (e y_max) (e (c a)) := dist_nonneg
        dsimp only [r]; linarith
      have hrR : r < R a := by dsimp only [r]; linarith
      refine ⟨r, hrpos, hrR, fun y hy => ?_⟩
      refine ⟨e y, ?_, e.left_inv (hVa_src hy)⟩
      have hle : dist (e y) (e (c a)) ≤ dist (e y_max) (e (c a)) := hmax hy
      show dist (e y) (e (c a)) ≤ r
      dsimp only [r]; linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨R a / 2, half_pos hRpos, half_lt_self hRpos, by simp [hne]⟩
  choose r hrpos hrR hVr using hr_ex
  let g : α → X → ℝ := fun a => plBumpAt n (c a) (r a) (R a)
  have hg_pl : ∀ a, IsPLFun n (g a) := fun a =>
    plBumpAt_isPLFun n (c a) (hrR a) (hα a).2.2.1
  have hg_supp : ∀ a, Function.support (g a) = B (c a) (R a) := fun a =>
    plBumpAt_support n (c a) (hrR a) (Metric.ball_subset_closedBall.trans (hα a).2.2.1)
  have hg_lf : LocallyFinite (fun a => Function.support (g a)) := by
    simpa only [hg_supp] using hlf
  let f : X → ℝ := fun x => sSup (Set.insert (0 : ℝ) (Set.range (fun a => g a x)))
  have hf_local : ∀ x : X, ∃ u : Finset α,
      f =ᶠ[nhds x] fun y => u.fold max (0 : ℝ) (fun a => g a y) := by
    intro x
    obtain ⟨W, hWnhds, hWfin⟩ := hg_lf x
    refine ⟨hWfin.toFinset, Filter.mem_of_superset hWnhds fun y hy => ?_⟩
    have hzero : ∀ a, a ∉ hWfin.toFinset → g a y = 0 := by
      intro a ha
      by_contra hne
      exact ha (hWfin.mem_toFinset.mpr ⟨y, hne, hy⟩)
    have hbdd : BddAbove (Set.insert (0 : ℝ) (Set.range (fun a => g a y))) := by
      refine ⟨1, ?_⟩
      rintro z (rfl | ⟨a, rfl⟩)
      · exact zero_le_one
      · exact (plBumpAt_mem_Icc n _ _ _ _).2
    have hfold_ge_zero : ∀ s : Finset α, 0 ≤ s.fold max (0 : ℝ) (fun a => g a y) := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert a u ha ih => rw [Finset.fold_insert ha]; exact le_max_of_le_right ih
    have hfold_ge : ∀ (s : Finset α) a, a ∈ s →
        g a y ≤ s.fold max (0 : ℝ) (fun a => g a y) := by
      intro s
      induction s using Finset.induction with
      | empty => intro a ha; exact (Finset.notMem_empty a ha).elim
      | @insert b u hb ih =>
        intro a ha
        rw [Finset.fold_insert hb]
        rcases Finset.mem_insert.mp ha with rfl | hau
        · exact le_max_left _ _
        · exact le_max_of_le_right (ih a hau)
    have hfold_le : ∀ (s : Finset α) (M : ℝ), 0 ≤ M → (∀ a ∈ s, g a y ≤ M) →
        s.fold max (0 : ℝ) (fun a => g a y) ≤ M := by
      intro s
      induction s using Finset.induction with
      | empty => intro M hM0 _; simpa using hM0
      | @insert b u hb ih =>
        intro M hM0 hMa
        rw [Finset.fold_insert hb]
        exact max_le (hMa b (Finset.mem_insert_self b u))
          (ih M hM0 fun a ha => hMa a (Finset.mem_insert_of_mem ha))
    apply le_antisymm
    · refine csSup_le (Set.insert_nonempty 0 _) ?_
      rintro z (rfl | ⟨a, rfl⟩)
      · exact hfold_ge_zero _
      · by_cases ha : a ∈ hWfin.toFinset
        · exact hfold_ge _ a ha
        · dsimp only; rw [hzero a ha]; exact hfold_ge_zero _
    · refine hfold_le _ _ (le_csSup hbdd (Set.mem_insert 0 _)) fun a _ => ?_
      exact le_csSup hbdd (Set.mem_insert_of_mem _ (Set.mem_range_self a))
  have hf_pl : IsPLFun n f := by
    refine isPLFun_of_eventuallyEq fun x => ?_
    obtain ⟨u, hu⟩ := hf_local x
    exact ⟨_, isPLFun_finset_fold_max u 0 (fun a _ => hg_pl a), hu⟩
  refine ⟨⟨f, hf_pl.1⟩, hf_pl, ?_, ?_, ?_⟩
  · intro x hxs
    have hga : ∀ a, g a x = 0 := by
      intro a
      by_contra hne
      have hmem : x ∈ B (c a) (R a) := by rw [← hg_supp a]; exact hne
      have hsub := (hα a).2.2.2
      exact hsub (Set.image_mono Metric.ball_subset_closedBall hmem) hxs
    change sSup (Set.insert (0 : ℝ) (Set.range (fun a => g a x))) = 0
    have hset : Set.insert (0 : ℝ) (Set.range (fun a => g a x)) = {0} := by
      ext z
      simp only [hga, Set.mem_singleton_iff]
      exact ⟨fun h => by rcases h with rfl | ⟨_, h0⟩ <;> [rfl; exact h0.symm], Or.inl⟩
    rw [hset, csSup_singleton]
  · intro x hxt
    obtain ⟨a, hxa⟩ := Set.mem_iUnion.mp (htV hxt)
    have hga1 : g a x = 1 := by
      obtain ⟨v, hv, hveq⟩ := hVr a hxa
      have hv_t : v ∈ (chartAt (Fin n → ℝ) (c a)).target :=
        (hα a).2.2.1 (Metric.closedBall_subset_closedBall (hrR a).le hv)
      have hx_src : x ∈ (chartAt (Fin n → ℝ) (c a)).source := by
        rw [← hveq]; exact (chartAt (Fin n → ℝ) (c a)).map_target hv_t
      have hx_ball : chartAt (Fin n → ℝ) (c a) x ∈
          Metric.closedBall (chartAt (Fin n → ℝ) (c a) (c a)) (r a) := by
        rw [← hveq, (chartAt (Fin n → ℝ) (c a)).right_inv hv_t]
        exact hv
      exact plBumpAt_eq_one n (c a) (hrR a) hx_src hx_ball
    have hbdd : BddAbove (Set.insert (0 : ℝ) (Set.range (fun b => g b x))) := by
      refine ⟨1, ?_⟩
      rintro z (rfl | ⟨b, rfl⟩)
      · exact zero_le_one
      · exact (plBumpAt_mem_Icc n _ _ _ _).2
    show f x = 1
    apply le_antisymm
    · refine csSup_le (Set.insert_nonempty 0 _) ?_
      rintro z (rfl | ⟨b, rfl⟩)
      · exact zero_le_one
      · exact (plBumpAt_mem_Icc n (c b) (r b) (R b) x).2
    · rw [← hga1]
      exact le_csSup hbdd (Set.mem_insert_of_mem _ (Set.mem_range_self a))
  · intro x
    have hbdd : BddAbove (Set.insert (0 : ℝ) (Set.range (fun b => g b x))) := by
      refine ⟨1, ?_⟩
      rintro z (rfl | ⟨b, rfl⟩)
      · exact zero_le_one
      · exact (plBumpAt_mem_Icc n (c b) (r b) (R b) x).2
    refine ⟨le_csSup hbdd (Set.mem_insert 0 _), ?_⟩
    refine csSup_le (Set.insert_nonempty 0 _) ?_
    rintro z (rfl | ⟨b, rfl⟩)
    · exact zero_le_one
    · exact (plBumpAt_mem_Icc n (c b) (r b) (R b) x).2

lemma le_finset_fold_max_base {ι : Type*} (s : Finset ι) (b : ℝ) (f : ι → ℝ) :
    b ≤ s.fold max b f := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a u ha ih => rw [Finset.fold_insert ha]; exact le_max_of_le_right ih

lemma le_finset_fold_max {ι : Type*} (s : Finset ι) (b : ℝ) (f : ι → ℝ) {i : ι} (hi : i ∈ s) :
    f i ≤ s.fold max b f := by
  classical
  induction s using Finset.induction with
  | empty => exact (Finset.notMem_empty i hi).elim
  | @insert a u ha ih =>
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hi with rfl | hu
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih hu)

lemma finset_fold_max_le {ι : Type*} (s : Finset ι) (b M : ℝ) (f : ι → ℝ)
    (hb : b ≤ M) (hf : ∀ i ∈ s, f i ≤ M) :
    s.fold max b f ≤ M := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hb
  | @insert a u ha ih =>
    rw [Finset.fold_insert ha]
    exact max_le (hf a (Finset.mem_insert_self a u))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Convert a PL `BumpCovering` into a PL partition of unity using max-telescoping along
`WellOrderingRel`, avoiding division or multiplication (which do not preserve PL). -/
lemma plPartitionOfUnity_of_bumpCovering {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℝ) X] [HasGroupoid X (plGroupoid n)]
    {ι : Type*} (U : ι → Set X) (b : BumpCovering ι X Set.univ)
    (hb_pl : ∀ i, IsPLFun n (b i)) (hb_sub : b.IsSubordinate U) :
    ∃ f : ι → X → ℝ, IsPLPartitionOfUnity n U f := by
  classical
  let prevMax : ι → X → ℝ := fun i x =>
    sSup (Set.insert (0 : ℝ) ((fun j => b j x) '' {j | WellOrderingRel j i}))
  let f : ι → X → ℝ := fun i x => max 0 (b i x - prevMax i x)
  have hprev_eq_fold : ∀ (i : ι) (x : X) (t : Finset ι),
      (∀ j, WellOrderingRel j i → b j x ≠ 0 → j ∈ t) →
      prevMax i x = (t.filter (fun j => WellOrderingRel j i)).fold max (0 : ℝ) (fun j => b j x) := by
    intro i x t ht
    let s := t.filter (fun j => WellOrderingRel j i)
    have hbdd : BddAbove (Set.insert (0 : ℝ) ((fun j => b j x) '' {j | WellOrderingRel j i})) := by
      refine ⟨1, ?_⟩
      rintro z (rfl | ⟨j, _, rfl⟩)
      · exact zero_le_one
      · exact b.le_one j x
    apply le_antisymm
    · refine csSup_le (Set.insert_nonempty 0 _) ?_
      rintro z (rfl | ⟨j, hjlt, rfl⟩)
      · exact le_finset_fold_max_base s 0 _
      · by_cases hbz : b j x = 0
        · dsimp only; rw [hbz]; exact le_finset_fold_max_base s 0 _
        · exact le_finset_fold_max s 0 (fun j => b j x) (Finset.mem_filter.mpr ⟨ht j hjlt hbz, hjlt⟩)
    · refine finset_fold_max_le s 0 _ _ (le_csSup hbdd (Set.mem_insert 0 _)) fun j hj => ?_
      exact le_csSup hbdd (Set.mem_insert_of_mem _ ⟨j, (Finset.mem_filter.mp hj).2, rfl⟩)
  have hprev_nonneg : ∀ i x, 0 ≤ prevMax i x := by
    intro i x
    have hbdd : BddAbove (Set.insert (0 : ℝ) ((fun j => b j x) '' {j | WellOrderingRel j i})) := by
      refine ⟨1, ?_⟩
      rintro z (rfl | ⟨j, _, rfl⟩)
      · exact zero_le_one
      · exact b.le_one j x
    exact le_csSup hbdd (Set.mem_insert 0 _)
  have hsupp_sub : ∀ i, Function.support (f i) ⊆ Function.support (b i) := by
    intro i x hx hbz
    apply hx
    simp only [f, hbz, zero_sub]
    exact max_eq_left (neg_nonpos.mpr (hprev_nonneg i x))
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine isPLFun_of_eventuallyEq fun x => ?_
    obtain ⟨W, hWnhds, hWfin⟩ := b.locallyFinite x
    let s := hWfin.toFinset.filter (fun j => WellOrderingRel j i)
    refine ⟨fun y => max 0 (b i y - s.fold max (0 : ℝ) (fun j => b j y)),
      isPLFun_max (isPLFun_const 0)
        (isPLFun_sub (hb_pl i) (isPLFun_finset_fold_max s 0 (fun j _ => hb_pl j))), ?_⟩
    refine Filter.mem_of_superset hWnhds fun y hy => ?_
    simp only [f]
    congr 2
    exact hprev_eq_fold i y hWfin.toFinset fun j _ hjb =>
      hWfin.mem_toFinset.mpr ⟨y, hjb, hy⟩
  · intro i x
    exact le_max_left _ _
  · intro i
    exact (closure_mono (hsupp_sub i)).trans (hb_sub i)
  · exact (b.locallyFinite.subset hsupp_sub).closure
  · intro x
    let s : Finset ι := (b.point_finite x).toFinset
    have hs_supp : Function.support (fun i => f i x) ⊆ (s : Set ι) := by
      intro i hi
      exact (b.point_finite x).mem_toFinset.mpr (hsupp_sub i hi)
    rw [finsum_eq_sum_of_support_subset _ hs_supp]
    let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
    have hterm : ∀ i ∈ s,
        f i x = (s.filter (fun j => j ≤ i)).fold max (0 : ℝ) (fun j => b j x) -
          (s.filter (fun j => j < i)).fold max (0 : ℝ) (fun j => b j x) := by
      intro i hi
      have hp : prevMax i x = (s.filter (fun j => j < i)).fold max (0 : ℝ) (fun j => b j x) := by
        convert hprev_eq_fold i x s fun j _ hjb => (b.point_finite x).mem_toFinset.mpr hjb using 2
        ext j
        simp only [Finset.mem_filter]
        rfl
      have hfilt : s.filter (fun j => j ≤ i) = insert i (s.filter (fun j => j < i)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hjs, hle⟩
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hjs, hlt⟩
        · rintro (rfl | ⟨hjs, hlt⟩)
          · exact ⟨hi, le_rfl⟩
          · exact ⟨hjs, le_of_lt hlt⟩
      have hni : i ∉ s.filter (fun j => j < i) := by simp
      rw [hfilt, Finset.fold_insert hni]
      simp only [f, hp]
      by_cases hle : b i x ≤ (s.filter (fun j => j < i)).fold max (0 : ℝ) (fun j => b j x)
      · rw [max_eq_right hle, sub_self, max_eq_left (sub_nonpos.mpr hle)]
      · push Not at hle
        rw [max_eq_left hle.le, max_eq_right (sub_nonneg.mpr hle.le)]
    rw [Finset.sum_congr rfl hterm]
    have htelescope : ∀ (u : Finset ι),
        ∑ i ∈ u, ((u.filter (fun j => j ≤ i)).fold max (0 : ℝ) (fun j => b j x) -
          (u.filter (fun j => j < i)).fold max (0 : ℝ) (fun j => b j x)) =
          u.fold max (0 : ℝ) (fun j => b j x) := by
      intro u
      induction u using Finset.strongInduction with
      | H u ih =>
        by_cases hne : u.Nonempty
        · let m := u.max' hne
          have hm : m ∈ u := Finset.max'_mem u hne
          let u' := u.erase m
          have hu'_ssub : u' ⊂ u := Finset.erase_ssubset hm
          have hsum_split : ∑ i ∈ u,
              ((u.filter (fun j => j ≤ i)).fold max (0 : ℝ) (fun j => b j x) -
                (u.filter (fun j => j < i)).fold max (0 : ℝ) (fun j => b j x)) =
              ((u.filter (fun j => j ≤ m)).fold max (0 : ℝ) (fun j => b j x) -
                (u.filter (fun j => j < m)).fold max (0 : ℝ) (fun j => b j x)) +
              ∑ i ∈ u', ((u.filter (fun j => j ≤ i)).fold max (0 : ℝ) (fun j => b j x) -
                (u.filter (fun j => j < i)).fold max (0 : ℝ) (fun j => b j x)) :=
            (Finset.add_sum_erase u _ hm).symm
          rw [hsum_split]
          have hle_m : u.filter (fun j => j ≤ m) = u :=
            Finset.filter_true_of_mem fun j hj => Finset.le_max' u j hj
          have hlt_m : u.filter (fun j => j < m) = u' := by
            ext j
            simp only [u', Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨hju, hlt⟩; exact ⟨ne_of_lt hlt, hju⟩
            · rintro ⟨hne', hju⟩; exact ⟨hju, lt_of_le_of_ne (Finset.le_max' u j hju) hne'⟩
          have hcongr_u' : ∀ i ∈ u',
              ((u.filter (fun j => j ≤ i)).fold max (0 : ℝ) (fun j => b j x) -
                (u.filter (fun j => j < i)).fold max (0 : ℝ) (fun j => b j x)) =
              ((u'.filter (fun j => j ≤ i)).fold max (0 : ℝ) (fun j => b j x) -
                (u'.filter (fun j => j < i)).fold max (0 : ℝ) (fun j => b j x)) := by
            intro i hi
            have him : i < m :=
              lt_of_le_of_ne (Finset.le_max' u i (Finset.mem_of_mem_erase hi))
                (Finset.ne_of_mem_erase hi)
            have h1 : u.filter (fun j => j ≤ i) = u'.filter (fun j => j ≤ i) := by
              ext j
              simp only [u', Finset.mem_filter, Finset.mem_erase]
              exact ⟨fun ⟨hju, hji⟩ => ⟨⟨ne_of_lt (lt_of_le_of_lt hji him), hju⟩, hji⟩,
                fun ⟨⟨_, hju⟩, hji⟩ => ⟨hju, hji⟩⟩
            have h2 : u.filter (fun j => j < i) = u'.filter (fun j => j < i) := by
              ext j
              simp only [u', Finset.mem_filter, Finset.mem_erase]
              exact ⟨fun ⟨hju, hji⟩ => ⟨⟨ne_of_lt (hji.trans him), hju⟩, hji⟩,
                fun ⟨⟨_, hju⟩, hji⟩ => ⟨hju, hji⟩⟩
            rw [h1, h2]
          rw [hle_m, hlt_m, Finset.sum_congr rfl hcongr_u', ih u' hu'_ssub]
          ring
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
          simp
    rw [htelescope s]
    have hind : b (b.ind x (Set.mem_univ x)) x = 1 := b.ind_apply x (Set.mem_univ x)
    have hind_mem : b.ind x (Set.mem_univ x) ∈ s :=
      (b.point_finite x).mem_toFinset.mpr (show b (b.ind x (Set.mem_univ x)) x ≠ 0 by
        rw [hind]; exact one_ne_zero)
    have hge1 : 1 ≤ s.fold max (0 : ℝ) (fun j => b j x) := by
      rw [← hind]
      exact le_finset_fold_max s 0 (fun j => b j x) hind_mem
    have hle1 : s.fold max (0 : ℝ) (fun j => b j x) ≤ 1 :=
      finset_fold_max_le s 0 1 (fun j => b j x) zero_le_one fun a _ => b.le_one a x
    exact le_antisymm hle1 hge1

lemma exists_plPartitionOfUnity_sigmaCompact {n : ℕ} {X : Type*} [TopologicalSpace X]
    [T2Space X] [SigmaCompactSpace X] [ChartedSpace (Fin n → ℝ) X]
    [HasGroupoid X (plGroupoid n)] {ι : Type*} (U : ι → Set X)
    (hopen : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = Set.univ) :
    ∃ f : ι → X → ℝ, IsPLPartitionOfUnity n U f := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (Fin n → ℝ) X
  obtain ⟨b, hb_pl, hb_sub⟩ := BumpCovering.exists_isSubordinate_of_prop
    (IsPLFun n)
    (fun s t hs ht hd => exists_plFun_zero_one_of_isClosed hs ht hd)
    isClosed_univ U hopen hcov.symm.subset
  exact plPartitionOfUnity_of_bumpCovering U b hb_pl hb_sub

/-- Part 2 of the main theorem: every open cover of a Hausdorff paracompact PL manifold admits
a subordinate PL partition of unity. -/
lemma exists_plPartitionOfUnity {n : ℕ} {X : Type*} [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X] [ChartedSpace (Fin n → ℝ) X]
    [HasGroupoid X (plGroupoid n)] {ι : Type*} (U : ι → Set X)
    (hopen : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = Set.univ) :
    ∃ f : ι → X → ℝ, IsPLPartitionOfUnity n U f := by
  classical
  have : LocallyConnectedSpace X := locallyConnectedSpace_of_chartedSpace_rn (n := n)
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (Fin n → ℝ) X
  let compOpen : ConnectedComponents X → Opens X := fun α =>
    ⟨ConnectedComponents.mk ⁻¹' {α}, by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe α
      have hEq : ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x} = connectedComponent x := by
        ext y
        simp only [mem_preimage, mem_singleton_iff, ConnectedComponents.coe_eq_coe']
      rw [hEq]
      exact isOpen_connectedComponent⟩
  have hcomp_closed : ∀ α, IsClosed (compOpen α : Set X) := by
    intro α
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe α
    have hEq : (compOpen (ConnectedComponents.mk x) : Set X) = connectedComponent x := by
      ext y
      simp only [compOpen, Opens.coe_mk, mem_preimage, mem_singleton_iff,
        ConnectedComponents.coe_eq_coe']
    rw [hEq]
    exact isClosed_connectedComponent
  have hcomp_exists : ∀ α : ConnectedComponents X,
      ∃ f : ι → (compOpen α) → ℝ,
        IsPLPartitionOfUnity n (fun i => (Subtype.val : compOpen α → X) ⁻¹' U i) f := by
    intro α
    obtain ⟨x₀, rfl⟩ := ConnectedComponents.surjective_coe α
    have hEq : (compOpen (ConnectedComponents.mk x₀) : Set X) = connectedComponent x₀ := by
      ext y
      simp only [compOpen, Opens.coe_mk, mem_preimage, mem_singleton_iff,
        ConnectedComponents.coe_eq_coe']
    have : ConnectedSpace (compOpen (ConnectedComponents.mk x₀)) := by
      have hconn : IsConnected (compOpen (ConnectedComponents.mk x₀) : Set X) := by
        rw [hEq]; exact isConnected_connectedComponent
      exact isConnected_iff_connectedSpace.mp hconn
    have : ParacompactSpace (compOpen (ConnectedComponents.mk x₀)) :=
      (hcomp_closed _).isClosedEmbedding_subtypeVal.paracompactSpace
    have : LocallyCompactSpace (compOpen (ConnectedComponents.mk x₀)) :=
      ChartedSpace.locallyCompactSpace (Fin n → ℝ) _
    have : SigmaCompactSpace (compOpen (ConnectedComponents.mk x₀)) :=
      sigmaCompactSpace_of_connected_paracompact
    have : HasGroupoid (compOpen (ConnectedComponents.mk x₀)) (plGroupoid n) :=
      Opens.instHasGroupoid (plGroupoid n) (compOpen (ConnectedComponents.mk x₀))
    refine exists_plPartitionOfUnity_sigmaCompact
      (fun i => (Subtype.val : compOpen (ConnectedComponents.mk x₀) → X) ⁻¹' U i)
      (fun i => (hopen i).preimage continuous_subtype_val) ?_
    ext ⟨y, _⟩
    simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]
    exact Set.iUnion_eq_univ_iff.mp hcov y
  choose fcomp hfcomp using hcomp_exists
  let f : ι → X → ℝ := fun i x =>
    fcomp (ConnectedComponents.mk x) i ⟨x, rfl⟩
  have hf_agree : ∀ (α : ConnectedComponents X) (i : ι) (y : compOpen α),
      f i y.1 = fcomp α i y := by
    intro α i ⟨y, hy⟩
    have hα : ConnectedComponents.mk y = α := hy
    dsimp only [f]
    subst hα
    rfl
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [isPLFun_iff_local]
    intro x
    let α := ConnectedComponents.mk x
    let s := compOpen α
    let x' : s := ⟨x, rfl⟩
    have hpl : IsPLFun n (fcomp α i) := (hfcomp α).1 i
    have hloc := hpl.2 x'
    let e := chartAt (Fin n → ℝ) x
    let e' := chartAt (Fin n → ℝ) x'
    have he'_sub : e'.target ⊆ e.target := e.subtypeRestr_target_subset ⟨x'⟩
    refine ⟨e'.target, e'.open_target, ?_, he'_sub, ?_⟩
    · have := e'.map_source (mem_chart_source _ x')
      simpa [e', Opens.chartAt_eq, e] using this
    · refine isPLOn_congr hloc fun v hv => ?_
      have hsym : (e'.symm v : X) = e.symm v :=
        (e.subtypeRestr_symm_eqOn ⟨x'⟩ hv).symm
      rw [← hsym, hf_agree α i (e'.symm v)]
  · intro i x
    exact (hfcomp (ConnectedComponents.mk x)).2.1 i ⟨x, rfl⟩
  · intro i x hx
    let α := ConnectedComponents.mk x
    let s := compOpen α
    have hx' : (⟨x, rfl⟩ : s) ∈ tsupport (fcomp α i) := by
      rw [tsupport, mem_closure_iff] at hx ⊢
      intro V hV hxV
      obtain ⟨W, hWopen, hWV⟩ := isOpen_induced_iff.mp hV
      have hWs : IsOpen (W ∩ (s : Set X)) := hWopen.inter s.2
      have hxWs : x ∈ W ∩ (s : Set X) := ⟨by
        have : (⟨x, rfl⟩ : s) ∈ Subtype.val ⁻¹' W := by rw [hWV]; exact hxV
        exact this, rfl⟩
      obtain ⟨y, hyWs, hyf⟩ := hx (W ∩ (s : Set X)) hWs hxWs
      refine ⟨⟨y, hyWs.2⟩, ?_, ?_⟩
      · rw [← hWV]; exact hyWs.1
      · change fcomp α i ⟨y, hyWs.2⟩ ≠ 0
        rw [← hf_agree α i ⟨y, hyWs.2⟩]
        exact hyf
    exact (hfcomp α).2.2.1 i hx'
  · intro x
    let α := ConnectedComponents.mk x
    let s := compOpen α
    obtain ⟨V, hVnhds, hVfin⟩ := (hfcomp α).2.2.2.1 ⟨x, rfl⟩
    obtain ⟨W, hWV, hWopen, hxW⟩ := mem_nhds_iff.mp hVnhds
    obtain ⟨W', hW'open, hW'eq⟩ := isOpen_induced_iff.mp hWopen
    let N := W' ∩ (s : Set X)
    have hNopen : IsOpen N := hW'open.inter s.2
    have hxN : x ∈ N := ⟨by
      have : (⟨x, rfl⟩ : s) ∈ Subtype.val ⁻¹' W' := by rw [hW'eq]; exact hxW
      exact this, rfl⟩
    refine ⟨N, hNopen.mem_nhds hxN, hVfin.subset fun i hi => ?_⟩
    obtain ⟨y, hyts, hyN⟩ := hi
    have hyV : (⟨y, hyN.2⟩ : s) ∈ V := hWV (by rw [← hW'eq]; exact hyN.1)
    have hyts' : (⟨y, hyN.2⟩ : s) ∈ tsupport (fcomp α i) := by
      change (⟨y, hyN.2⟩ : s) ∈ closure (Function.support (fcomp α i))
      rw [mem_closure_iff]
      intro O hO hyO
      obtain ⟨O', hO'open, hO'eq⟩ := isOpen_induced_iff.mp hO
      have hOs : IsOpen (O' ∩ (s : Set X)) := hO'open.inter s.2
      have hyOs : y ∈ O' ∩ (s : Set X) := ⟨by
        have : (⟨y, hyN.2⟩ : s) ∈ Subtype.val ⁻¹' O' := by rw [hO'eq]; exact hyO
        exact this, hyN.2⟩
      obtain ⟨z, hzOs, hzf⟩ := mem_closure_iff.mp hyts (O' ∩ (s : Set X)) hOs hyOs
      refine ⟨⟨z, hzOs.2⟩, ?_, ?_⟩
      · rw [← hO'eq]; exact hzOs.1
      · change fcomp α i ⟨z, hzOs.2⟩ ≠ 0
        rw [← hf_agree α i ⟨z, hzOs.2⟩]
        exact hzf
    exact ⟨⟨y, hyN.2⟩, hyts', hyV⟩
  · intro x
    exact (hfcomp (ConnectedComponents.mk x)).2.2.2.2 ⟨x, rfl⟩

/-! ### Section 4: Global proper PL embedding into `ℕ →₀ ℝ` -/

lemma isPLOn_pi {m d : ℕ} {f : (Fin m → ℝ) → (Fin d → ℝ)} {U : Set (Fin m → ℝ)}
    (hU : IsOpen U) (hf : ∀ i : Fin d, IsPLOn (fun x => f x i) U) :
    IsPLOn f U := by
  induction d with
  | zero =>
    have hEq : f = fun _ => Fin.elim0 := by
      ext x i; exact Fin.elim0 i
    rw [hEq]
    exact isPLOn_const Fin.elim0 hU
  | succ d ih =>
    have hinit : IsPLOn (fun x (i : Fin d) => f x i.castSucc) U :=
      ih fun i => hf i.castSucc
    have hlast : IsPLOn (fun x => f x (Fin.last d)) U := hf (Fin.last d)
    have hprod := isPLOn_prod hinit hlast
    let L : ((Fin d → ℝ) × ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        map_add' := fun p q => by
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.snoc]
        map_smul' := fun r p => by
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.snoc] }
    have hcomp := isPLOn_comp_affine_left L.toAffineMap hprod
    refine isPLOn_congr hcomp fun x _ => ?_
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [L, Fin.snoc]

lemma isClosedPolyhedron_eq_set {d : ℕ} (M : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) :
    IsClosedPolyhedron {y : Fin d → ℝ | y = M y} := by
  let diff : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ) := AffineMap.id ℝ (Fin d → ℝ) - M
  have hEq : {y : Fin d → ℝ | y = M y} =
      ⋂ i : Fin d, ({y | diff.linear y i ≤ -(diff 0 i)} ∩
        {y | -(diff.linear y i) ≤ diff 0 i}) := by
    ext y
    simp only [mem_ofPred_eq, mem_iInter, mem_inter_iff]
    have hdiff : ∀ i, y i - M y i = diff.linear y i + diff 0 i := by
      intro i
      have h1 : diff y = diff.linear y + diff 0 := by
        have := diff.map_vadd 0 y
        simp only [vadd_eq_add, add_zero] at this
        simpa [add_comm] using this
      have h2 := congr_fun h1 i
      simpa [diff] using h2
    constructor
    · intro hy i
      have hi : y i = M y i := congr_fun hy i
      have := hdiff i
      constructor <;> linarith
    · intro h
      ext i
      have h1 := (h i).1
      have h2 := (h i).2
      have := hdiff i
      linarith
  rw [hEq]
  have hbi : IsClosedPolyhedron (⋂ i ∈ (Finset.univ : Finset (Fin d)),
      ({y : Fin d → ℝ | diff.linear y i ≤ -(diff 0 i)} ∩
        {y : Fin d → ℝ | -(diff.linear y i) ≤ diff 0 i})) := by
    refine isClosedPolyhedron_biInter (Finset.univ : Finset (Fin d)) _ fun i _ => ?_
    have h1 : IsClosedPolyhedron {y : Fin d → ℝ | diff.linear y i ≤ -(diff 0 i)} := by
      simpa [LinearMap.comp_apply, LinearMap.proj_apply] using
        isClosedPolyhedron_halfspace
          ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp diff.linear) (-(diff 0 i))
    have h2 : IsClosedPolyhedron {y : Fin d → ℝ | -(diff.linear y i) ≤ diff 0 i} := by
      simpa [LinearMap.comp_apply, LinearMap.proj_apply] using
        isClosedPolyhedron_halfspace
          (-((LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp diff.linear)) (diff 0 i)
    exact isClosedPolyhedron_inter h1 h2
  simpa only [Finset.mem_univ, Set.iInter_true] using hbi

lemma isClosedPolyhedron_image_of_leftInverse {n d : ℕ}
    (A : (Fin n → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) (L : (Fin d → ℝ) →ᵃ[ℝ] (Fin n → ℝ))
    {P : Set (Fin n → ℝ)} (hP : IsClosedPolyhedron P)
    (hLA : ∀ u ∈ P, L (A u) = u) :
    IsClosedPolyhedron (A '' P) := by
  have hEq : A '' P = {y : Fin d → ℝ | y = (A.comp L) y} ∩ L ⁻¹' P := by
    ext y
    simp only [mem_image, mem_inter_iff, mem_ofPred_eq, mem_preimage, AffineMap.coe_comp,
      Function.comp_apply]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨by rw [hLA u hu], by rwa [hLA u hu]⟩
    · rintro ⟨hy, hLy⟩
      exact ⟨L y, hLy, hy.symm⟩
  rw [hEq]
  exact isClosedPolyhedron_inter (isClosedPolyhedron_eq_set (A.comp L))
    (isClosedPolyhedron_preimage_affine L hP)

/-- Data of a global proper PL embedding of a `σ`-compact Hausdorff PL `n`-manifold `X` into
`ℕ →₀ ℝ`, with affine local chart inverses and finite polyhedral decompositions on each slice
`m ≤ Φ x 0 ≤ m + 1`. -/
structure ProperPLEmbedding (n : ℕ) (X : Type*) [TopologicalSpace X]
    [ChartedSpace (Fin n → ℝ) X] where
  Φ : X → (ℕ →₀ ℝ)
  injective : Function.Injective Φ
  rho_nonneg : ∀ x, 0 ≤ Φ x 0
  isCompact_sublevel : ∀ M : ℝ, IsCompact {x : X | Φ x 0 ≤ M}
  coord_pl : ∀ t : ℕ, IsPLFun n (fun x => Φ x t)
  local_chart_inv : ∀ x : X, ∃ (e : OpenPartialHomeomorph X (Fin n → ℝ)) (W : Set X)
      (L : (ℕ →₀ ℝ) →ᵃ[ℝ] (Fin n → ℝ)),
    e ∈ atlas (Fin n → ℝ) X ∧ IsOpen W ∧ x ∈ W ∧ W ⊆ e.source ∧
    (∀ y ∈ W, L (Φ y) = e y)
  sliceDim : ℕ → ℕ
  sliceDim_pos : ∀ m, 1 ≤ sliceDim m
  sliceDim_mono : Monotone sliceDim
  slice_vanish : ∀ (m : ℕ) (x : X), Φ x 0 ≤ (m : ℝ) + 1 → ∀ t, sliceDim m ≤ t → Φ x t = 0
  slice_polyhedra : ∀ m : ℕ, ∃ (r : ℕ) (P : Fin r → Set (Fin (sliceDim m) → ℝ)) (R : ℝ),
    0 < R ∧
    (∀ j, IsClosedPolyhedron (P j)) ∧
    (∀ j, ∀ y ∈ P j, ∀ i : Fin (sliceDim m), |y i| < R) ∧
    (∀ j, ∀ y ∈ P j, (m : ℝ) ≤ y ⟨0, sliceDim_pos m⟩ ∧ y ⟨0, sliceDim_pos m⟩ ≤ (m : ℝ) + 1) ∧
    (⋃ j, P j) = (fun x => fun i : Fin (sliceDim m) => Φ x i.val) ''
      {x : X | (m : ℝ) ≤ Φ x 0 ∧ Φ x 0 ≤ (m : ℝ) + 1}

lemma exists_properPLEmbedding {n : ℕ} {X : Type*} [TopologicalSpace X]
    [T2Space X] [SigmaCompactSpace X] [ChartedSpace (Fin n → ℝ) X]
    [HasGroupoid X (plGroupoid n)] :
    Nonempty (ProperPLEmbedding n X) := by
  classical
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (Fin n → ℝ) X
  let B : ∀ x : X, ℝ → Set X := fun x R =>
    (chartAt (Fin n → ℝ) x).symm '' Metric.ball (chartAt (Fin n → ℝ) x x) R
  let p : ∀ x : X, ℝ → Prop := fun x R =>
    0 < R ∧ Metric.closedBall (chartAt (Fin n → ℝ) x x) R ⊆ (chartAt (Fin n → ℝ) x).target
  have hB : ∀ x ∈ (Set.univ : Set X), (nhds x).HasBasis (p x) (B x) := by
    intro x _
    let e := chartAt (Fin n → ℝ) x
    have hx : x ∈ e.source := mem_chart_source _ x
    refine ⟨fun W => ?_⟩
    constructor
    · intro hW
      have h1 : e.target ∩ e.symm ⁻¹' W ∈ nhds (e x) := by
        refine Filter.inter_mem (e.open_target.mem_nhds (e.map_source hx)) ?_
        have hcont : ContinuousAt e.symm (e x) := e.symm.continuousAt (e.map_source hx)
        exact hcont.preimage_mem_nhds (by simpa [e.left_inv hx] using hW)
      obtain ⟨ε, hεpos, hεsub⟩ := Metric.mem_nhds_iff.mp h1
      refine ⟨ε / 2, ⟨half_pos hεpos, (Metric.closedBall_subset_ball (half_lt_self hεpos)).trans
        (hεsub.trans Set.inter_subset_left)⟩, ?_⟩
      rintro y ⟨v, hv, rfl⟩
      exact (hεsub (Metric.ball_subset_ball (half_lt_self hεpos).le hv)).2
    · rintro ⟨R, ⟨hRpos, hRsub⟩, hBW⟩
      have hopen : IsOpen (B x R) := by
        have hEq : B x R = e.source ∩ e ⁻¹' Metric.ball (e x) R := by
          ext y
          constructor
          · rintro ⟨v, hv, rfl⟩
            exact ⟨e.map_target (hRsub (Metric.ball_subset_closedBall hv)), by
              show e (e.symm v) ∈ Metric.ball (e x) R
              rw [e.right_inv (hRsub (Metric.ball_subset_closedBall hv))]
              exact hv⟩
          · rintro ⟨hy, hyv⟩
            exact ⟨e y, hyv, e.left_inv hy⟩
        rw [hEq]
        exact e.continuousOn_toFun.isOpen_inter_preimage e.open_source Metric.isOpen_ball
      have hxB : x ∈ B x R := ⟨e x, Metric.mem_ball_self hRpos, e.left_inv hx⟩
      exact Filter.mem_of_superset (hopen.mem_nhds hxB) hBW
  obtain ⟨α, c, R, hα, hcov, hlf⟩ :=
    refinement_of_locallyCompact_sigmaCompact_of_nhds_basis_set isClosed_univ hB
  have hBopen : ∀ a : α, IsOpen (B (c a) (R a)) := by
    intro a
    let e := chartAt (Fin n → ℝ) (c a)
    have hRsub := (hα a).2.2
    have hEq : B (c a) (R a) = e.source ∩ e ⁻¹' Metric.ball (e (c a)) (R a) := by
      ext y
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨e.map_target (hRsub (Metric.ball_subset_closedBall hv)), by
          show e (e.symm v) ∈ Metric.ball (e (c a)) (R a)
          rw [e.right_inv (hRsub (Metric.ball_subset_closedBall hv))]
          exact hv⟩
      · rintro ⟨hy, hyv⟩
        exact ⟨e y, hyv, e.left_inv hy⟩
    rw [hEq]
    exact e.continuousOn_toFun.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  have hBcomp : ∀ a : α, IsCompact (closure (B (c a) (R a))) := by
    intro a
    let e := chartAt (Fin n → ℝ) (c a)
    have hK : IsCompact (e.symm '' Metric.closedBall (e (c a)) (R a)) :=
      (isCompact_closedBall (e (c a)) (R a)).image_of_continuousOn
        (e.continuousOn_invFun.mono (hα a).2.2)
    exact hK.of_isClosed_subset isClosed_closure
      (closure_minimal (Set.image_mono Metric.ball_subset_closedBall) hK.isClosed)
  have hα_count : Countable α := by
    obtain ⟨K, hKcomp, hKcov⟩ := SigmaCompactSpace.exists_compact_covering (X := X)
    have hfin_k : ∀ k : ℕ, {a : α | (B (c a) (R a) ∩ K k).Nonempty}.Finite := by
      intro k
      have hopen : ∀ x ∈ K k, ∃ U ∈ nhds x, {a | (B (c a) (R a) ∩ U).Nonempty}.Finite :=
        fun x _ => hlf x
      choose U hUnhds hUfin using hopen
      obtain ⟨t, ht⟩ := (hKcomp k).elim_nhds_subcover' U hUnhds
      refine (t.finite_toSet.biUnion fun x _ => hUfin x.1 x.2).subset fun a ha => ?_
      obtain ⟨z, hzB, hzK⟩ := ha
      obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp (ht hzK)
      exact Set.mem_iUnion₂.mpr ⟨x, hx, ⟨z, hzB, hzx⟩⟩
    have huniv : (Set.univ : Set α) = ⋃ k : ℕ, {a : α | (B (c a) (R a) ∩ K k).Nonempty} := by
      ext a
      simp only [mem_univ, mem_iUnion, mem_ofPred_eq, true_iff]
      have hca : c a ∈ B (c a) (R a) :=
        ⟨chartAt (Fin n → ℝ) (c a) (c a), Metric.mem_ball_self (hα a).2.1,
          (chartAt (Fin n → ℝ) (c a)).left_inv (mem_chart_source _ (c a))⟩
      obtain ⟨k, hk⟩ := Set.iUnion_eq_univ_iff.mp hKcov (c a)
      exact ⟨k, c a, hca, hk⟩
    have hcount_univ : (Set.univ : Set α).Countable := by
      rw [huniv]
      exact Set.countable_iUnion fun k => (hfin_k k).countable
    exact Set.countable_univ_iff.mp hcount_univ
  obtain ⟨idx, hidx_inj⟩ := @Countable.exists_injective_nat α hα_count
  -- Shrink B to smaller closed sets inside open balls W a of radius r' a < R a
  obtain ⟨V, hVcov, hVclosed, hVB⟩ :=
    exists_subset_iUnion_closed_subset isClosed_univ hBopen (fun x _ => hlf.point_finite x) hcov
  have hr_ex : ∀ a : α, ∃ r' : ℝ, 0 < r' ∧ r' < R a ∧
      V a ⊆ (chartAt (Fin n → ℝ) (c a)).symm '' Metric.ball (chartAt (Fin n → ℝ) (c a) (c a)) r' := by
    intro a
    let e := chartAt (Fin n → ℝ) (c a)
    have hRpos := (hα a).2.1
    have hRsub := (hα a).2.2
    have hVa_comp : IsCompact (V a) :=
      (hBcomp a).of_isClosed_subset (hVclosed a) ((hVB a).trans subset_closure)
    have hVa_src : V a ⊆ e.source := fun y hy => by
      obtain ⟨v, hv, rfl⟩ := hVB a hy
      exact e.map_target (hRsub (Metric.ball_subset_closedBall hv))
    by_cases hne : (V a).Nonempty
    · have hcont : ContinuousOn (fun y => dist (e y) (e (c a))) (V a) :=
        (continuous_id.dist continuous_const).comp_continuousOn (e.continuousOn_toFun.mono hVa_src)
      obtain ⟨y_max, hy_max, hmax⟩ := hVa_comp.exists_isMaxOn hne hcont
      obtain ⟨v_max, hv_max, hv_eq⟩ := hVB a hy_max
      have hdist_lt : dist (e y_max) (e (c a)) < R a := by
        rw [← hv_eq, e.right_inv (hRsub (Metric.ball_subset_closedBall hv_max))]
        exact Metric.mem_ball.mp hv_max
      let r' := (dist (e y_max) (e (c a)) + R a) / 2
      have hrpos : 0 < r' := by
        have : 0 ≤ dist (e y_max) (e (c a)) := dist_nonneg
        dsimp only [r']; linarith
      have hrR : r' < R a := by dsimp only [r']; linarith
      refine ⟨r', hrpos, hrR, fun y hy => ?_⟩
      refine ⟨e y, ?_, e.left_inv (hVa_src hy)⟩
      have hle : dist (e y) (e (c a)) ≤ dist (e y_max) (e (c a)) := hmax hy
      show dist (e y) (e (c a)) < r'
      dsimp only [r']; linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨R a / 2, half_pos hRpos, half_lt_self hRpos, by simp [hne]⟩
  choose r' hr'pos hr'R hVr' using hr_ex
  let W : α → Set X := fun a =>
    (chartAt (Fin n → ℝ) (c a)).symm '' Metric.ball (chartAt (Fin n → ℝ) (c a) (c a)) (r' a)
  have hWopen : ∀ a, IsOpen (W a) := by
    intro a
    let e := chartAt (Fin n → ℝ) (c a)
    have hRsub := (hα a).2.2
    have hEq : W a = e.source ∩ e ⁻¹' Metric.ball (e (c a)) (r' a) := by
      ext y
      constructor
      · rintro ⟨v, hv, rfl⟩
        have hv_t : v ∈ e.target :=
          hRsub (Metric.closedBall_subset_closedBall (hr'R a).le (Metric.ball_subset_closedBall hv))
        exact ⟨e.map_target hv_t, by
          show e (e.symm v) ∈ Metric.ball (e (c a)) (r' a)
          rw [e.right_inv hv_t]; exact hv⟩
      · rintro ⟨hy, hyv⟩
        exact ⟨e y, hyv, e.left_inv hy⟩
    rw [hEq]
    exact e.continuousOn_toFun.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  have hWcov : ∀ x : X, ∃ a : α, x ∈ W a := fun x => by
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hVcov (Set.mem_univ x))
    exact ⟨a, hVr' a ha⟩
  have hWsub_src : ∀ a, W a ⊆ (chartAt (Fin n → ℝ) (c a)).source := by
    intro a y hy
    obtain ⟨v, hv, rfl⟩ := hy
    exact (chartAt (Fin n → ℝ) (c a)).map_target
      ((hα a).2.2 (Metric.closedBall_subset_closedBall (hr'R a).le (Metric.ball_subset_closedBall hv)))
  -- Bump functions g a = 1 on W a, supported in B (c a) (R a)
  let g : α → X → ℝ := fun a => plBumpAt n (c a) (r' a) (R a)
  have hg_pl : ∀ a, IsPLFun n (g a) := fun a =>
    plBumpAt_isPLFun n (c a) (hr'R a) (hα a).2.2
  have hg_supp : ∀ a, Function.support (g a) = B (c a) (R a) := fun a =>
    plBumpAt_support n (c a) (hr'R a) (Metric.ball_subset_closedBall.trans (hα a).2.2)
  have hg_one : ∀ a, ∀ x ∈ W a, g a x = 1 := by
    intro a x hx
    obtain ⟨v, hv, rfl⟩ := hx
    have hv_t : v ∈ (chartAt (Fin n → ℝ) (c a)).target :=
      (hα a).2.2 (Metric.closedBall_subset_closedBall (hr'R a).le (Metric.ball_subset_closedBall hv))
    refine plBumpAt_eq_one n (c a) (hr'R a) ((chartAt (Fin n → ℝ) (c a)).map_target hv_t) ?_
    rw [(chartAt (Fin n → ℝ) (c a)).right_inv hv_t]
    exact Metric.ball_subset_closedBall hv
  -- Clamped chart coordinates psi a x j
  let psi : α → X → (Fin n → ℝ) := fun a x j =>
    if x ∈ (chartAt (Fin n → ℝ) (c a)).source then
      max (-(R a * g a x)) (min (R a * g a x)
        (chartAt (Fin n → ℝ) (c a) x j - chartAt (Fin n → ℝ) (c a) (c a) j))
    else 0
  have hpsi_zero : ∀ a x, x ∉ B (c a) (R a) → ∀ j, psi a x j = 0 := by
    intro a x hx j
    have hgz : g a x = 0 := Function.notMem_support.mp (by rwa [hg_supp a])
    simp only [psi, hgz, mul_zero, neg_zero]
    split_ifs
    · rcases le_total (0 : ℝ) (chartAt (Fin n → ℝ) (c a) x j - chartAt (Fin n → ℝ) (c a) (c a) j)
        with h | h
      · rw [min_eq_left h, max_self]
      · rw [min_eq_right h, max_eq_left h]
    · rfl
  have hpsi_eq : ∀ a, ∀ x ∈ B (c a) (R a), g a x = 1 →
      ∀ j, psi a x j = chartAt (Fin n → ℝ) (c a) x j - chartAt (Fin n → ℝ) (c a) (c a) j := by
    intro a x hx hg1 j
    obtain ⟨v, hv, rfl⟩ := hx
    have hv_t : v ∈ (chartAt (Fin n → ℝ) (c a)).target :=
      (hα a).2.2 (Metric.ball_subset_closedBall hv)
    have hsrc : (chartAt (Fin n → ℝ) (c a)).symm v ∈ (chartAt (Fin n → ℝ) (c a)).source :=
      (chartAt (Fin n → ℝ) (c a)).map_target hv_t
    have hdist : |v j - chartAt (Fin n → ℝ) (c a) (c a) j| < R a := by
      have := (dist_pi_lt_iff (hα a).2.1).mp (Metric.mem_ball.mp hv) j
      rwa [Real.dist_eq] at this
    have habs := abs_lt.mp hdist
    simp only [psi, hsrc, ↓reduceIte, hg1, mul_one, (chartAt (Fin n → ℝ) (c a)).right_inv hv_t]
    rw [min_eq_right habs.2.le, max_eq_right habs.1.le]
  have hpsi_pl : ∀ a j, IsPLFun n (fun x => psi a x j) := by
    intro a j
    let e := chartAt (Fin n → ℝ) (c a)
    rw [isPLFun_iff_local]
    intro x
    by_cases hxs : x ∈ e.source
    · let t := (chartAt (Fin n → ℝ) x).symm ≫ₕ e
      have ht_mem : t ∈ plGroupoid n :=
        (plGroupoid n).compatible (chart_mem_atlas _ x) (chart_mem_atlas _ (c a))
      have hv_src : chartAt (Fin n → ℝ) x x ∈ t.source := by
        refine ⟨(chartAt (Fin n → ℝ) x).map_source (mem_chart_source _ x), ?_⟩
        simpa [(chartAt (Fin n → ℝ) x).left_inv (mem_chart_source _ x)] using hxs
      refine ⟨t.source, t.open_source, hv_src, Set.inter_subset_left, ?_⟩
      have hcoord : IsPLOn (fun v => e ((chartAt (Fin n → ℝ) x).symm v) j) t.source := by
        have hproj : IsPLOn (fun u : Fin n → ℝ => u j) Set.univ :=
          isPLOn_affine (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).toAffineMap isOpen_univ
        exact isPLOn_comp ht_mem.1 hproj t.open_source (fun _ _ => Set.mem_univ _)
      have hga_on : IsPLOn (fun v => g a ((chartAt (Fin n → ℝ) x).symm v)) t.source :=
        isPLOn_mono ((hg_pl a).2 x) Set.inter_subset_left t.open_source
      have hRg : IsPLOn (fun v => R a * g a ((chartAt (Fin n → ℝ) x).symm v)) t.source := by
        simpa [smul_eq_mul] using isPLOn_smul_const (R a) hga_on
      have hpl := isPLOn_max (isPLOn_neg hRg)
        (isPLOn_min hRg (isPLOn_sub hcoord (isPLOn_const (e (c a) j) t.open_source)))
      refine isPLOn_congr hpl fun v hv => ?_
      have hsym_src : (chartAt (Fin n → ℝ) x).symm v ∈ e.source := hv.2
      simp only [psi, e, hsym_src, ↓reduceIte]
    · have hcomp_closed : IsClosed (e.symm '' Metric.closedBall (e (c a)) (R a)) :=
        ((isCompact_closedBall (e (c a)) (R a)).image_of_continuousOn
          (e.continuousOn_invFun.mono (hα a).2.2)).isClosed
      have hx_not : x ∉ e.symm '' Metric.closedBall (e (c a)) (R a) := by
        rintro ⟨v, hv, rfl⟩
        exact hxs (e.map_target ((hα a).2.2 hv))
      let U := (e.symm '' Metric.closedBall (e (c a)) (R a))ᶜ
      let V' := (chartAt (Fin n → ℝ) x).target ∩ (chartAt (Fin n → ℝ) x).symm ⁻¹' U
      have hV'open : IsOpen V' :=
        (chartAt (Fin n → ℝ) x).continuousOn_invFun.isOpen_inter_preimage
          (chartAt (Fin n → ℝ) x).open_target hcomp_closed.isOpen_compl
      have hxV' : chartAt (Fin n → ℝ) x x ∈ V' := by
        refine ⟨(chartAt (Fin n → ℝ) x).map_source (mem_chart_source _ x), ?_⟩
        show (chartAt (Fin n → ℝ) x).symm (chartAt (Fin n → ℝ) x x) ∈ U
        rw [(chartAt (Fin n → ℝ) x).left_inv (mem_chart_source _ x)]
        exact hx_not
      refine ⟨V', hV'open, hxV', Set.inter_subset_left, ?_⟩
      refine isPLOn_congr (isPLOn_const (0 : ℝ) hV'open) fun v hv => ?_
      have hnotB : (chartAt (Fin n → ℝ) x).symm v ∉ B (c a) (R a) :=
        fun hmem => hv.2 (Set.image_mono Metric.ball_subset_closedBall hmem)
      exact hpsi_zero a _ hnotB j
  -- Proper PL function rho : X → [0, ∞)
  obtain ⟨h, hh_pl, hh_nonneg, hh_sub, hh_lf, hh_sum⟩ :=
    exists_plPartitionOfUnity_sigmaCompact (n := n) (fun a => B (c a) (R a)) hBopen
      (Set.eq_univ_of_univ_subset hcov)
  let rho : X → ℝ := fun x => ∑ᶠ a : α, (idx a : ℝ) * h a x
  have hrho_nonneg : ∀ x, 0 ≤ rho x := fun x =>
    finsum_nonneg fun a => mul_nonneg (Nat.cast_nonneg _) (hh_nonneg a x)
  have hrho_pl : IsPLFun n rho := by
    refine isPLFun_of_eventuallyEq fun x => ?_
    obtain ⟨U, hUnhds, hUfin⟩ := hh_lf x
    refine ⟨fun y => ∑ a ∈ hUfin.toFinset, (idx a : ℝ) * h a y, ?_, ?_⟩
    · have hsum_pl : ∀ s : Finset α, IsPLFun n (fun y => ∑ a ∈ s, (idx a : ℝ) * h a y) := by
        intro s
        induction s using Finset.induction with
        | empty => simpa using isPLFun_const 0
        | @insert a u ha ih =>
          have hEq : (fun y => ∑ b ∈ insert a u, (idx b : ℝ) * h b y) =
              fun y => (idx a : ℝ) * h a y + ∑ b ∈ u, (idx b : ℝ) * h b y := by
            ext y; exact Finset.sum_insert ha
          rw [hEq]
          exact isPLFun_add (isPLFun_smul_const _ (hh_pl a)) ih
      exact hsum_pl hUfin.toFinset
    · refine Filter.mem_of_superset hUnhds fun y hy => ?_
      refine finsum_eq_sum_of_support_subset _ fun a ha => ?_
      have hha : h a y ≠ 0 := right_ne_zero_of_mul ha
      exact hUfin.mem_toFinset.mpr ⟨y, subset_closure hha, hy⟩
  have hrho_proper : ∀ M : ℝ, IsCompact {x : X | rho x ≤ M} := by
    intro M
    let S : Set α := {a : α | (idx a : ℝ) ≤ M}
    have hSfin : S.Finite := by
      have hsub : S ⊆ idx ⁻¹' (Finset.range (Nat.floor (max M 0) + 1) : Set ℕ) := by
        intro a ha
        simp only [mem_preimage, Finset.mem_coe, Finset.mem_range]
        have hle : (idx a : ℝ) ≤ max M 0 := le_trans ha (le_max_left M 0)
        have hnat : idx a ≤ Nat.floor (max M 0) :=
          (Nat.le_floor_iff (le_max_right M 0)).mpr hle
        omega
      exact ((Finset.range _).finite_toSet.preimage hidx_inj.injOn).subset hsub
    have hKcomp : IsCompact (⋃ a ∈ S, closure (B (c a) (R a))) :=
      hSfin.isCompact_biUnion fun a _ => hBcomp a
    have hsub : {x : X | rho x ≤ M} ⊆ ⋃ a ∈ S, closure (B (c a) (R a)) := by
      intro x hx
      by_contra hnot
      have hzero : ∀ a ∈ S, h a x = 0 := by
        intro a ha
        by_contra hne
        exact hnot (Set.mem_iUnion₂.mpr ⟨a, ha, subset_closure (hh_sub a (subset_closure hne))⟩)
      have hfinx : (Function.support fun a => h a x).Finite := by
        obtain ⟨U, hUnhds, hUfin⟩ := hh_lf x
        exact hUfin.subset fun a ha => ⟨x, subset_closure ha, mem_of_mem_nhds hUnhds⟩
      have hsum1 : ∑ a ∈ hfinx.toFinset, h a x = 1 := by
        rw [← hh_sum x]
        exact (finsum_eq_sum_of_support_subset _ fun a ha => hfinx.mem_toFinset.mpr ha).symm
      have hrho_eq : rho x = ∑ a ∈ hfinx.toFinset, (idx a : ℝ) * h a x := by
        refine finsum_eq_sum_of_support_subset _ fun a ha => ?_
        exact hfinx.mem_toFinset.mpr (right_ne_zero_of_mul ha)
      have hgt : ∀ a ∈ hfinx.toFinset, M * h a x < (idx a : ℝ) * h a x := by
        intro a ha
        have hpos : 0 < h a x :=
          lt_of_le_of_ne (hh_nonneg a x) (Ne.symm (hfinx.mem_toFinset.mp ha))
        have hnotS : a ∉ S := fun haS => (hfinx.mem_toFinset.mp ha) (hzero a haS)
        have hlt : M < (idx a : ℝ) := lt_of_not_ge hnotS
        exact mul_lt_mul_of_pos_right hlt hpos
      have hne_fin : hfinx.toFinset.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum1
        exact zero_ne_one hsum1
      have hstrict : ∑ a ∈ hfinx.toFinset, M * h a x <
          ∑ a ∈ hfinx.toFinset, (idx a : ℝ) * h a x :=
        Finset.sum_lt_sum_of_nonempty hne_fin hgt
      rw [← Finset.mul_sum, hsum1, mul_one, ← hrho_eq] at hstrict
      exact not_lt_of_ge hx hstrict
    exact hKcomp.of_isClosed_subset (isClosed_le hrho_pl.1 continuous_const) hsub
  -- Assemble the embedding Φ : X → (ℕ →₀ ℝ)
  let rawCoord : X → ℕ → ℝ := fun x t =>
    if t = 0 then rho x
    else
      let q := (t - 1) / (n + 1)
      let rem := (t - 1) % (n + 1)
      if hq : ∃ a : α, idx a = q then
        let a := hq.choose
        if rem = 0 then g a x
        else if hrem : rem - 1 < n then psi a x ⟨rem - 1, hrem⟩
        else 0
      else 0
  have hraw_slot_g : ∀ x (a : α), rawCoord x (1 + idx a * (n + 1)) = g a x := by
    intro x a
    have hne : 1 + idx a * (n + 1) ≠ 0 := by omega
    have hq : (1 + idx a * (n + 1) - 1) / (n + 1) = idx a := by
      rw [Nat.add_sub_cancel_left]
      exact Nat.mul_div_left (idx a) (Nat.succ_pos n)
    have hr : (1 + idx a * (n + 1) - 1) % (n + 1) = 0 := by
      rw [Nat.add_sub_cancel_left]
      exact Nat.mul_mod_left (idx a) (n + 1)
    simp only [rawCoord, hne, ↓reduceIte, hq, hr]
    have hex : ∃ b : α, idx b = idx a := ⟨a, rfl⟩
    rw [dif_pos hex]
    congr 1
    exact hidx_inj hex.choose_spec
  have hraw_slot_psi : ∀ x (a : α) (j : Fin n),
      rawCoord x (1 + idx a * (n + 1) + 1 + j.val) = psi a x j := by
    intro x a j
    have hne : 1 + idx a * (n + 1) + 1 + j.val ≠ 0 := by omega
    have hsub : 1 + idx a * (n + 1) + 1 + j.val - 1 = idx a * (n + 1) + (j.val + 1) := by omega
    have hjlt : j.val + 1 < n + 1 := Nat.add_lt_add_right j.isLt 1
    have hq : (1 + idx a * (n + 1) + 1 + j.val - 1) / (n + 1) = idx a := by
      rw [hsub, Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt hjlt, add_zero]
    have hr : (1 + idx a * (n + 1) + 1 + j.val - 1) % (n + 1) = j.val + 1 := by
      rw [hsub, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hjlt]
    simp only [rawCoord, hne, ↓reduceIte, hq, hr]
    have hex : ∃ b : α, idx b = idx a := ⟨a, rfl⟩
    rw [dif_pos hex]
    have hne0 : j.val + 1 ≠ 0 := Nat.succ_ne_zero j.val
    rw [if_neg hne0]
    have hrem : j.val + 1 - 1 < n := by omega
    rw [dif_pos hrem]
    have ha_eq : hex.choose = a := hidx_inj hex.choose_spec
    rw [ha_eq]
    congr 1
  have hraw_vanish_of_not_B : ∀ x t, t ≠ 0 →
      (∀ a : α, idx a = (t - 1) / (n + 1) → x ∉ B (c a) (R a)) → rawCoord x t = 0 := by
    intro x t ht0 hnot
    simp only [rawCoord, ht0, ↓reduceIte]
    split_ifs with hq hrem hlt
    · have ha_not := hnot hq.choose hq.choose_spec
      exact Function.notMem_support.mp (by rwa [hg_supp])
    · have ha_not := hnot hq.choose hq.choose_spec
      exact hpsi_zero hq.choose x ha_not _
    · rfl
    · rfl
  have hraw_fin : ∀ x : X, (Function.support (rawCoord x)).Finite := by
    intro x
    have hfin_a : {a : α | x ∈ B (c a) (R a)}.Finite := hlf.point_finite x
    let S : Set ℕ := insert 0 (⋃ a ∈ {a : α | x ∈ B (c a) (R a)},
      Finset.Ico (1 + idx a * (n + 1)) (1 + (idx a + 1) * (n + 1)))
    have hSfin : S.Finite :=
      (hfin_a.biUnion fun a _ => (Finset.Ico _ _).finite_toSet).insert 0
    refine hSfin.subset fun t ht => ?_
    by_cases ht0 : t = 0
    · rw [ht0]; exact Set.mem_insert 0 _
    · right
      have hne : rawCoord x t ≠ 0 := ht
      by_contra hnot
      apply hne
      refine hraw_vanish_of_not_B x t ht0 fun a ha hxa => hnot ?_
      refine Set.mem_iUnion₂.mpr ⟨a, hxa, ?_⟩
      simp only [Finset.mem_coe, Finset.mem_Ico]
      have hdiv := Nat.div_add_mod (t - 1) (n + 1)
      have hmod : (t - 1) % (n + 1) < n + 1 := Nat.mod_lt (t - 1) (Nat.succ_pos n)
      rw [← ha] at hdiv
      have hmul : (n + 1) * idx a = idx a * (n + 1) := Nat.mul_comm _ _
      have h2 : (idx a + 1) * (n + 1) = idx a * (n + 1) + (n + 1) := by ring
      omega
  let Φ : X → (ℕ →₀ ℝ) := fun x => Finsupp.ofSupportFinite (rawCoord x) (hraw_fin x)
  have hΦ_apply : ∀ x t, Φ x t = rawCoord x t := fun _ _ => rfl
  have hΦ_zero : ∀ x, Φ x 0 = rho x := fun x => by simp [hΦ_apply, rawCoord]
  have hΦ_coord_pl : ∀ t : ℕ, IsPLFun n (fun x => Φ x t) := by
    intro t
    simp only [hΦ_apply, rawCoord]
    by_cases ht0 : t = 0
    · simpa [ht0] using hrho_pl
    · simp only [ht0, ↓reduceIte]
      split_ifs with hq hrem hlt
      · exact hg_pl hq.choose
      · exact hpsi_pl hq.choose ⟨(t - 1) % (n + 1) - 1, hlt⟩
      · exact isPLFun_const 0
      · exact isPLFun_const 0
  have hΦ_inj : Function.Injective Φ := by
    intro x y hxy
    obtain ⟨a, hxa⟩ := hWcov x
    have hgx : g a x = 1 := hg_one a x hxa
    have hgy : g a y = 1 := by
      have := congr_arg (fun z : ℕ →₀ ℝ => z (1 + idx a * (n + 1))) hxy
      simpa only [hΦ_apply, hraw_slot_g, hgx] using this.symm
    have hyB : y ∈ B (c a) (R a) := by
      rw [← hg_supp a]
      exact show g a y ≠ 0 by rw [hgy]; exact one_ne_zero
    have hxB : x ∈ B (c a) (R a) :=
      Set.image_mono (Metric.ball_subset_ball (hr'R a).le) hxa
    have hpsieq : ∀ j : Fin n, psi a x j = psi a y j := by
      intro j
      have := congr_arg (fun z : ℕ →₀ ℝ => z (1 + idx a * (n + 1) + 1 + j.val)) hxy
      simpa only [hΦ_apply, hraw_slot_psi] using this
    have heeq : chartAt (Fin n → ℝ) (c a) x = chartAt (Fin n → ℝ) (c a) y := by
      ext j
      have h1 := hpsi_eq a x hxB hgx j
      have h2 := hpsi_eq a y hyB hgy j
      have h3 := hpsieq j
      linarith
    have hx_src : x ∈ (chartAt (Fin n → ℝ) (c a)).source := hWsub_src a hxa
    have hy_src : y ∈ (chartAt (Fin n → ℝ) (c a)).source := by
      obtain ⟨v, hv, rfl⟩ := hyB
      exact (chartAt (Fin n → ℝ) (c a)).map_target ((hα a).2.2 (Metric.ball_subset_closedBall hv))
    calc x = (chartAt (Fin n → ℝ) (c a)).symm (chartAt (Fin n → ℝ) (c a) x) :=
            ((chartAt (Fin n → ℝ) (c a)).left_inv hx_src).symm
      _ = (chartAt (Fin n → ℝ) (c a)).symm (chartAt (Fin n → ℝ) (c a) y) := by rw [heeq]
      _ = y := (chartAt (Fin n → ℝ) (c a)).left_inv hy_src
  have hlocal_inv : ∀ x : X, ∃ (e : OpenPartialHomeomorph X (Fin n → ℝ)) (W' : Set X)
      (L : (ℕ →₀ ℝ) →ᵃ[ℝ] (Fin n → ℝ)),
      e ∈ atlas (Fin n → ℝ) X ∧ IsOpen W' ∧ x ∈ W' ∧ W' ⊆ e.source ∧
      (∀ y ∈ W', L (Φ y) = e y) := by
    intro x
    obtain ⟨a, hxa⟩ := hWcov x
    let e := chartAt (Fin n → ℝ) (c a)
    let lin : (ℕ →₀ ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun z j => z (1 + idx a * (n + 1) + 1 + j.val)
        map_add' := fun z₁ z₂ => by ext j; simp
        map_smul' := fun r z => by ext j; simp }
    let L : (ℕ →₀ ℝ) →ᵃ[ℝ] (Fin n → ℝ) := lin.toAffineMap + AffineMap.const ℝ (ℕ →₀ ℝ) (e (c a))
    refine ⟨e, W a, L, chart_mem_atlas _ (c a), hWopen a, hxa, hWsub_src a, fun y hy => ?_⟩
    have hyB : y ∈ B (c a) (R a) := Set.image_mono (Metric.ball_subset_ball (hr'R a).le) hy
    ext j
    change Φ y (1 + idx a * (n + 1) + 1 + j.val) + e (c a) j = e y j
    rw [hΦ_apply, hraw_slot_psi, hpsi_eq a y hyB (hg_one a y hy) j]
    ring
  -- Slice dimension bound: on K_m = {x | rho x ≤ m + 2}, only finitely many a meet K_m
  have hN_ex : ∀ m : ℕ, ∃ N : ℕ, ∀ a : α,
      (B (c a) (R a) ∩ {x : X | rho x ≤ (m : ℝ) + 2}).Nonempty → idx a < N := by
    intro m
    have hcomp : IsCompact {x : X | rho x ≤ (m : ℝ) + 2} := hrho_proper _
    have hopen : ∀ x ∈ {x : X | rho x ≤ (m : ℝ) + 2},
        ∃ U ∈ nhds x, {a | (B (c a) (R a) ∩ U).Nonempty}.Finite := fun x _ => hlf x
    choose U hUnhds hUfin using hopen
    obtain ⟨t, ht⟩ := hcomp.elim_nhds_subcover' U hUnhds
    have hfin : {a : α | (B (c a) (R a) ∩ {x : X | rho x ≤ (m : ℝ) + 2}).Nonempty}.Finite := by
      refine (t.finite_toSet.biUnion fun x _ => hUfin x.1 x.2).subset fun a ha => ?_
      obtain ⟨z, hzB, hzK⟩ := ha
      obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp (ht hzK)
      exact Set.mem_iUnion₂.mpr ⟨x, hx, ⟨z, hzB, hzx⟩⟩
    refine ⟨hfin.toFinset.sup idx + 1, fun a ha => ?_⟩
    exact Nat.lt_succ_of_le (Finset.le_sup (f := idx) (hfin.mem_toFinset.mpr ha))
  choose N0 hN0 using hN_ex
  let N : ℕ → ℕ := Nat.rec (N0 0) (fun m prev => max prev (N0 (m + 1)))
  have hN_mono : Monotone N := by
    refine monotone_nat_of_le_succ fun m => le_max_left _ _
  have hN_ge : ∀ m, N0 m ≤ N m := by
    intro m
    cases m with
    | zero => exact le_rfl
    | succ m => exact le_max_right _ _
  let sliceDim : ℕ → ℕ := fun m => 1 + N m * (n + 1)
  have hsliceDim_pos : ∀ m, 1 ≤ sliceDim m := fun m => by dsimp [sliceDim]; omega
  have hsliceDim_mono : Monotone sliceDim := fun m₁ m₂ hm => by
    dsimp [sliceDim]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (hN_mono hm)) 1
  have hslice_vanish_ext : ∀ (m : ℕ) (x : X), rho x ≤ (m : ℝ) + 2 → ∀ t, sliceDim m ≤ t → Φ x t = 0 := by
    intro m x hx t ht
    rw [hΦ_apply]
    have ht0 : t ≠ 0 := by
      have := hsliceDim_pos m; omega
    refine hraw_vanish_of_not_B x t ht0 fun a ha hxa => ?_
    have hlt : idx a < N m := lt_of_lt_of_le (hN0 m a ⟨x, hxa, hx⟩) (hN_ge m)
    have hdiv : N m ≤ (t - 1) / (n + 1) := by
      have : N m * (n + 1) ≤ t - 1 := by dsimp [sliceDim] at ht; omega
      exact (Nat.le_div_iff_mul_le (Nat.succ_pos n)).mpr this
    omega
  -- Prove slice_polyhedra for each m : ℕ
  have hslice_poly : ∀ m : ℕ, ∃ (r : ℕ) (P : Fin r → Set (Fin (sliceDim m) → ℝ)) (Rbd : ℝ),
      0 < Rbd ∧
      (∀ j, IsClosedPolyhedron (P j)) ∧
      (∀ j, ∀ y ∈ P j, ∀ i : Fin (sliceDim m), |y i| < Rbd) ∧
      (∀ j, ∀ y ∈ P j, (m : ℝ) ≤ y ⟨0, hsliceDim_pos m⟩ ∧ y ⟨0, hsliceDim_pos m⟩ ≤ (m : ℝ) + 1) ∧
      (⋃ j, P j) = (fun x => fun i : Fin (sliceDim m) => Φ x i.val) ''
        {x : X | (m : ℝ) ≤ Φ x 0 ∧ Φ x 0 ≤ (m : ℝ) + 1} := by
    intro m
    let D := sliceDim m
    let Φm : X → (Fin D → ℝ) := fun x i => Φ x i.val
    let Sm : Set X := {x : X | (m : ℝ) ≤ Φ x 0 ∧ Φ x 0 ≤ (m : ℝ) + 1}
    have hSm_comp : IsCompact Sm := by
      have hclosed : IsClosed Sm :=
        (isClosed_le continuous_const hrho_pl.1).inter (isClosed_le hrho_pl.1 continuous_const)
      refine (hrho_proper ((m : ℝ) + 1)).of_isClosed_subset hclosed fun x hx => ?_
      show rho x ≤ (m : ℝ) + 1
      rw [← hΦ_zero]
      exact hx.2
    have hΦm_cont : Continuous Φm := continuous_pi fun i => (hΦ_coord_pl i.val).1
    -- For each x ∈ Sm, build finitely many bounded closed polyhedra covering a neighborhood of x in Sm
    have hlocal_poly : ∀ x ∈ Sm, ∃ (Ux : Set X) (rx : ℕ) (Qx : Fin rx → Set (Fin D → ℝ)),
        Ux ∈ nhds x ∧
        (∀ j, IsClosedPolyhedron (Qx j)) ∧
        (∀ j, Qx j ⊆ Φm '' Sm) ∧
        Φm '' (Ux ∩ Sm) ⊆ ⋃ j, Qx j := by
      intro x hxSm
      obtain ⟨a, hxa⟩ := hWcov x
      let e := chartAt (Fin n → ℝ) (c a)
      have ha_lt : idx a < N m := by
        have hxB : x ∈ B (c a) (R a) := Set.image_mono (Metric.ball_subset_ball (hr'R a).le) hxa
        have hxK : rho x ≤ (m : ℝ) + 2 := by
          have := hxSm.2; rw [hΦ_zero] at this; linarith
        exact lt_of_lt_of_le (hN0 m a ⟨x, hxB, hxK⟩) (hN_ge m)
      let Ux0 : Set X := W a ∩ {y : X | rho y < (m : ℝ) + 2}
      have hUx0_open : IsOpen Ux0 :=
        (hWopen a).inter (isOpen_lt hrho_pl.1 continuous_const)
      have hx_Ux0 : x ∈ Ux0 := ⟨hxa, show rho x < (m : ℝ) + 2 by
        have h1 := hxSm.2; rw [hΦ_zero] at h1; linarith⟩
      have hUx0_src : Ux0 ⊆ e.source := Set.inter_subset_left.trans (hWsub_src a)
      let Vx : Set (Fin n → ℝ) := e.target ∩ e.symm ⁻¹' Ux0
      have hVx_open : IsOpen Vx :=
        e.continuousOn_invFun.isOpen_inter_preimage e.open_target hUx0_open
      have hex_Vx : e x ∈ Vx := by
        refine ⟨e.map_source (hUx0_src hx_Ux0), ?_⟩
        simp only [mem_preimage, e.left_inv (hUx0_src hx_Ux0)]
        exact hx_Ux0
      have hΦm_pl : IsPLOn (fun u => Φm (e.symm u)) Vx := by
        refine isPLOn_pi hVx_open fun i => ?_
        exact isPLOn_mono ((hΦ_coord_pl i.val).2 (c a)) Set.inter_subset_left hVx_open
      obtain ⟨rx, P, A, hPpoly, hPnhds, hPsub, hPeq⟩ := hΦm_pl (e x) hex_Vx
      -- Affine left inverse L' : (Fin D → ℝ) →ᵃ[ℝ] (Fin n → ℝ)
      let lin' : (Fin D → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
        { toFun := fun z j => z ⟨1 + idx a * (n + 1) + 1 + j.val, by
            dsimp [D, sliceDim]
            have : (idx a + 1) * (n + 1) ≤ N m * (n + 1) :=
              Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ha_lt)
            have : idx a * (n + 1) + (n + 1) = (idx a + 1) * (n + 1) := by ring
            omega⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let L' : (Fin D → ℝ) →ᵃ[ℝ] (Fin n → ℝ) :=
        lin'.toAffineMap + AffineMap.const ℝ (Fin D → ℝ) (e (c a))
      have hL'_inv : ∀ u ∈ Vx, L' (Φm (e.symm u)) = u := by
        intro u hu
        have hyW : e.symm u ∈ W a := hu.2.1
        have hyB : e.symm u ∈ B (c a) (R a) :=
          Set.image_mono (Metric.ball_subset_ball (hr'R a).le) hyW
        ext j
        change Φ (e.symm u) (1 + idx a * (n + 1) + 1 + j.val) + e (c a) j = u j
        rw [hΦ_apply, hraw_slot_psi, hpsi_eq a (e.symm u) hyB (hg_one a _ hyW) j, e.right_inv hu.1]
        ring
      let sliceBand : Set (Fin D → ℝ) :=
        {y : Fin D → ℝ | (m : ℝ) ≤ y ⟨0, hsliceDim_pos m⟩ ∧ y ⟨0, hsliceDim_pos m⟩ ≤ (m : ℝ) + 1}
      have hband_poly : IsClosedPolyhedron sliceBand := by
        have h1 : IsClosedPolyhedron {y : Fin D → ℝ | -(y ⟨0, hsliceDim_pos m⟩) ≤ -(m : ℝ)} := by
          simpa [LinearMap.neg_apply, LinearMap.proj_apply] using
            isClosedPolyhedron_halfspace
              (-(LinearMap.proj (R := ℝ) (φ := fun _ : Fin D => ℝ) ⟨0, hsliceDim_pos m⟩)) (-(m : ℝ))
        have h2 : IsClosedPolyhedron {y : Fin D → ℝ | y ⟨0, hsliceDim_pos m⟩ ≤ (m : ℝ) + 1} := by
          simpa [LinearMap.proj_apply] using
            isClosedPolyhedron_halfspace
              (LinearMap.proj (R := ℝ) (φ := fun _ : Fin D => ℝ) ⟨0, hsliceDim_pos m⟩) ((m : ℝ) + 1)
        have hEq : sliceBand = {y | -(y ⟨0, hsliceDim_pos m⟩) ≤ -(m : ℝ)} ∩
            {y | y ⟨0, hsliceDim_pos m⟩ ≤ (m : ℝ) + 1} := by
          ext y; simp only [sliceBand, mem_inter_iff, mem_ofPred_eq]; constructor <;>
            intro h <;> constructor <;> linarith [h.1, h.2]
        rw [hEq]
        exact isClosedPolyhedron_inter h1 h2
      let Ux : Set X := e.source ∩ e ⁻¹' (⋃ j, P j)
      have hUx_nhds : Ux ∈ nhds x :=
        Filter.inter_mem (e.open_source.mem_nhds (hUx0_src hx_Ux0))
          ((e.continuousAt (hUx0_src hx_Ux0)).preimage_mem_nhds hPnhds)
      refine ⟨Ux, rx, fun j => A j '' P j ∩ sliceBand, hUx_nhds, ?_, ?_, ?_⟩
      · intro j
        refine isClosedPolyhedron_inter ?_ hband_poly
        refine isClosedPolyhedron_image_of_leftInverse (A j) L' (hPpoly j) fun u hu => ?_
        rw [← hPeq j hu]
        exact hL'_inv u (hPsub j hu)
      · intro j y hy
        obtain ⟨⟨u, huP, rfl⟩, hyb⟩ := hy
        have huVx : u ∈ Vx := hPsub j huP
        rw [← hPeq j huP] at hyb ⊢
        refine ⟨e.symm u, ?_, rfl⟩
        exact ⟨hyb.1, hyb.2⟩
      · rintro y ⟨z, ⟨hzUx, hzSm⟩, rfl⟩
        obtain ⟨j, hjP⟩ := Set.mem_iUnion.mp hzUx.2
        refine Set.mem_iUnion.mpr ⟨j, ?_, hzSm.1, hzSm.2⟩
        refine ⟨e z, hjP, ?_⟩
        rw [← hPeq j hjP]; dsimp only; rw [e.left_inv hzUx.1]
    choose Ux rx Qx hUx_nhds hQx_poly hQx_sub hQx_cov using hlocal_poly
    obtain ⟨t, ht⟩ := hSm_comp.elim_nhds_subcover' Ux hUx_nhds
    let idxList := (t.attach).biUnion fun x =>
      (Finset.univ : Finset (Fin (rx x.1.1 x.1.2))).image fun j => (⟨x.1, j⟩ : Σ x : Sm, Fin (rx x.1 x.2))
    let F := idxList.equivFin
    -- Get strict bounding radius Rbd > 0 from compactness of Φm '' Sm
    have hIm_comp : IsCompact (Φm '' Sm) := hSm_comp.image hΦm_cont
    obtain ⟨R0, hR0⟩ := hIm_comp.isBounded.subset_closedBall (0 : Fin D → ℝ)
    let Rbd : ℝ := max R0 0 + 1
    have hRbd_pos : 0 < Rbd := by dsimp [Rbd]; linarith [le_max_right R0 0]
    refine ⟨idxList.card, fun k => Qx (F.symm k).1.1.1 (F.symm k).1.1.2 (F.symm k).1.2,
      Rbd, hRbd_pos, ?_, ?_, ?_, ?_⟩
    · intro k
      exact hQx_poly _ _ _
    · intro k y hy i
      have hyIm : y ∈ Φm '' Sm := hQx_sub _ _ _ hy
      have hdist : dist y 0 ≤ R0 := Metric.mem_closedBall.mp (hR0 hyIm)
      have hR0_nonneg : 0 ≤ R0 := le_trans dist_nonneg hdist
      have hi : |y i| ≤ R0 := by
        have := (dist_pi_le_iff hR0_nonneg).mp hdist i
        simpa [Real.dist_eq] using this
      dsimp [Rbd]
      linarith [le_max_left R0 0]
    · intro k y hy
      obtain ⟨z, hzSm, rfl⟩ := hQx_sub _ _ _ hy
      exact ⟨hzSm.1, hzSm.2⟩
    · apply Set.Subset.antisymm
      · refine Set.iUnion_subset fun k => hQx_sub _ _ _
      · rintro y ⟨z, hzSm, rfl⟩
        obtain ⟨x, hxt, hzx⟩ := Set.mem_iUnion₂.mp (ht hzSm)
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hQx_cov x.1 x.2 ⟨z, ⟨hzx, hzSm⟩, rfl⟩)
        have hmem : (⟨x, j⟩ : Σ x : Sm, Fin (rx x.1 x.2)) ∈ idxList := by
          simp only [idxList, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image,
            Finset.mem_univ]
          exact ⟨⟨x, hxt⟩, j, rfl⟩
        refine Set.mem_iUnion.mpr ⟨F ⟨⟨x, j⟩, hmem⟩, ?_⟩
        rw [F.symm_apply_apply]
        exact hj
  exact ⟨{
    Φ := Φ
    injective := hΦ_inj
    rho_nonneg := fun x => by rw [hΦ_zero]; exact hrho_nonneg x
    isCompact_sublevel := fun M => by simpa only [hΦ_zero] using hrho_proper M
    coord_pl := hΦ_coord_pl
    local_chart_inv := hlocal_inv
    sliceDim := sliceDim
    sliceDim_pos := hsliceDim_pos
    sliceDim_mono := hsliceDim_mono
    slice_vanish := fun m x hx t ht =>
      hslice_vanish_ext m x (by rw [← hΦ_zero]; linarith) t ht
    slice_polyhedra := hslice_poly
  }⟩

/-! ### Section 5: Sign-vector hyperplane arrangements and global triangulation -/

noncomputable def realSign (r : ℝ) : Ordering :=
  if r < 0 then Ordering.lt else if r = 0 then Ordering.eq else Ordering.gt

lemma realSign_eq_lt {r : ℝ} : realSign r = Ordering.lt ↔ r < 0 := by
  unfold realSign
  split_ifs with h1 h2
  · simp [h1]
  · simp [h2]
  · simp [h1]

lemma realSign_eq_eq {r : ℝ} : realSign r = Ordering.eq ↔ r = 0 := by
  unfold realSign
  split_ifs with h1 h2
  · simp [ne_of_lt h1]
  · simp [h2]
  · simp [h2]

lemma realSign_eq_gt {r : ℝ} : realSign r = Ordering.gt ↔ 0 < r := by
  unfold realSign
  split_ifs with h1 h2
  · simp [not_lt_of_ge (le_of_lt h1)]
  · simp [h2]
  · have : 0 < r := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
    simp [this]

noncomputable def signVec {M : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : Fin M → E →ᵃ[ℝ] ℝ) (x : E) : Fin M → Ordering :=
  fun a => realSign (L a x)

def openCell {M : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : Fin M → E →ᵃ[ℝ] ℝ) (σ : Fin M → Ordering) : Set E :=
  {x | signVec L x = σ}

def closedCell {M : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : Fin M → E →ᵃ[ℝ] ℝ) (σ : Fin M → Ordering) : Set E :=
  {x | ∀ a, match σ a with
    | Ordering.lt => L a x ≤ 0
    | Ordering.eq => L a x = 0
    | Ordering.gt => 0 ≤ L a x}

def SignLe {M : ℕ} (τ σ : Fin M → Ordering) : Prop :=
  ∀ a, τ a = Ordering.eq ∨ τ a = σ a

def SignLt {M : ℕ} (τ σ : Fin M → Ordering) : Prop :=
  SignLe τ σ ∧ τ ≠ σ

def signCard {M : ℕ} (σ : Fin M → Ordering) : ℕ :=
  (Finset.univ.filter fun a => σ a ≠ Ordering.eq).card

def IsSignChain {M : ℕ} (C : Finset (Fin M → Ordering)) : Prop :=
  ∀ σ₁ ∈ C, ∀ σ₂ ∈ C, SignLe σ₁ σ₂ ∨ SignLe σ₂ σ₁

lemma signLe_refl {M : ℕ} (σ : Fin M → Ordering) : SignLe σ σ :=
  fun _ => Or.inr rfl

lemma signLe_trans {M : ℕ} {σ₁ σ₂ σ₃ : Fin M → Ordering}
    (h12 : SignLe σ₁ σ₂) (h23 : SignLe σ₂ σ₃) : SignLe σ₁ σ₃ := by
  intro a
  rcases h12 a with h1 | h1
  · exact Or.inl h1
  · rw [h1]; exact h23 a

lemma signLe_antisymm {M : ℕ} {σ₁ σ₂ : Fin M → Ordering}
    (h12 : SignLe σ₁ σ₂) (h21 : SignLe σ₂ σ₁) : σ₁ = σ₂ := by
  funext a
  rcases h12 a with h1 | h1
  · rcases h21 a with h2 | h2
    · rw [h1, h2]
    · exact h2.symm
  · exact h1

lemma signCard_lt_of_signLt {M : ℕ} {τ σ : Fin M → Ordering} (h : SignLt τ σ) :
    signCard τ < signCard σ := by
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rcases h.1 a with heq | heq
    · exact (ha heq).elim
    · rwa [← heq]
  · intro heq
    apply h.2
    funext a
    rcases h.1 a with hτ | hτ
    · by_cases hσ : σ a = Ordering.eq
      · rw [hτ, hσ]
      · have hmem : a ∈ Finset.univ.filter (fun b => σ b ≠ Ordering.eq) := by simp [hσ]
        rw [← heq] at hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact (hmem hτ).elim
    · exact hτ

lemma IsSignChain.exists_max {M : ℕ} {C : Finset (Fin M → Ordering)}
    (hC : IsSignChain C) (hne : C.Nonempty) :
    ∃ σ ∈ C, ∀ τ ∈ C, SignLe τ σ := by
  obtain ⟨σ, hσC, hmax⟩ := Finset.exists_max_image C signCard hne
  refine ⟨σ, hσC, fun τ hτC => ?_⟩
  rcases hC τ hτC σ hσC with hle | hge
  · exact hle
  · by_cases heq : σ = τ
    · subst heq; exact signLe_refl _
    · exfalso
      have hlt : signCard σ < signCard τ := signCard_lt_of_signLt ⟨hge, heq⟩
      exact not_lt_of_ge (hmax τ hτC) hlt

lemma mem_openCell_iff {M : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {L : Fin M → E →ᵃ[ℝ] ℝ} {σ : Fin M → Ordering} {x : E} :
    x ∈ openCell L σ ↔ ∀ a, match σ a with
      | Ordering.lt => L a x < 0
      | Ordering.eq => L a x = 0
      | Ordering.gt => 0 < L a x := by
  simp only [openCell, mem_ofPred_eq, funext_iff, signVec]
  refine forall_congr' fun a => ?_
  cases h : σ a <;> simp [realSign_eq_lt, realSign_eq_eq, realSign_eq_gt]

lemma mem_closedCell_of_mem_openCell {M : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {L : Fin M → E →ᵃ[ℝ] ℝ} {σ : Fin M → Ordering} {x : E} (hx : x ∈ openCell L σ) :
    x ∈ closedCell L σ := by
  intro a
  have ha := (mem_openCell_iff.mp hx) a
  cases h : σ a <;> simp only [h] at ha ⊢
  · exact le_of_lt ha
  · exact ha
  · exact le_of_lt ha

lemma closedCell_mono {M : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {L : Fin M → E →ᵃ[ℝ] ℝ} {τ σ : Fin M → Ordering} (h : SignLe τ σ) :
    closedCell L τ ⊆ closedCell L σ := by
  intro x hx a
  have ha := hx a
  rcases h a with hτ | hτ
  · simp only [hτ] at ha
    cases hσ : σ a <;> simp [ha]
  · simp only [← hτ]; exact ha

lemma signLe_of_mem_closedCell {M : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {L : Fin M → E →ᵃ[ℝ] ℝ} {σ : Fin M → Ordering} {x : E} (hx : x ∈ closedCell L σ) :
    SignLe (signVec L x) σ := by
  intro a
  have ha := hx a
  cases hσ : σ a <;> simp only [hσ] at ha
  · rcases lt_or_eq_of_le ha with hlt | heq
    · exact Or.inr (realSign_eq_lt.mpr hlt)
    · exact Or.inl (realSign_eq_eq.mpr heq)
  · exact Or.inl (realSign_eq_eq.mpr ha)
  · rcases lt_or_eq_of_le ha with hlt | heq
    · exact Or.inr (realSign_eq_gt.mpr hlt)
    · exact Or.inl (realSign_eq_eq.mpr heq.symm)

lemma affine_comb_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E →ᵃ[ℝ] ℝ) (a b : ℝ) (hab : a + b = 1) (p y : E) :
    f (a • p + b • y) = a * f p + b * f y := by
  have h1 : ∀ z, f z = f.linear z + f 0 := fun z => by
    have := f.map_vadd 0 z
    simp only [vadd_eq_add, add_zero] at this
    simpa [add_comm] using this
  rw [h1 (a • p + b • y), h1 p, h1 y, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  calc a * f.linear p + b * f.linear y + f 0
      = a * f.linear p + b * f.linear y + (a + b) * f 0 := by rw [hab, one_mul]
    _ = a * (f.linear p + f 0) + b * (f.linear y + f 0) := by ring

lemma affine_sum_apply {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E →ᵃ[ℝ] ℝ) (s : Finset ι) (w : ι → ℝ) (z : ι → E) (hw : ∑ i ∈ s, w i = 1) :
    f (∑ i ∈ s, w i • z i) = ∑ i ∈ s, w i * f (z i) := by
  have h1 : ∀ u, f u = f.linear u + f 0 := fun u => by
    have := f.map_vadd 0 u
    simp only [vadd_eq_add, add_zero] at this
    simpa [add_comm] using this
  rw [h1 (∑ i ∈ s, w i • z i), map_sum]
  have h2 : ∑ i ∈ s, w i * f (z i) = ∑ i ∈ s, (w i * f.linear (z i) + w i * f 0) :=
    Finset.sum_congr rfl fun i _ => by rw [h1 (z i), mul_add]
  rw [h2, Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]

lemma affine_sum_zero_apply {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E →ᵃ[ℝ] ℝ) (s : Finset ι) (w : ι → ℝ) (z : ι → E) (hw : ∑ i ∈ s, w i = 0) :
    f.linear (∑ i ∈ s, w i • z i) = ∑ i ∈ s, w i * f (z i) := by
  have h1 : ∀ u, f u = f.linear u + f 0 := fun u => by
    have := f.map_vadd 0 u
    simp only [vadd_eq_add, add_zero] at this
    simpa [add_comm] using this
  rw [map_sum]
  have h2 : ∑ i ∈ s, w i * f (z i) = ∑ i ∈ s, (w i * f.linear (z i) + w i * f 0) :=
    Finset.sum_congr rfl fun i _ => by rw [h1 (z i), mul_add]
  rw [h2, Finset.sum_add_distrib, ← Finset.sum_mul, hw, zero_mul, add_zero]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]

lemma mem_openCell_convex_combo {M : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {L : Fin M → E →ᵃ[ℝ] ℝ} {σ : Fin M → Ordering} {p y : E} {a b : ℝ}
    (hp : p ∈ openCell L σ) (hy : y ∈ closedCell L σ)
    (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • p + b • y ∈ openCell L σ := by
  rw [mem_openCell_iff] at hp ⊢
  intro i
  have hpi := hp i
  have hyi := hy i
  rw [affine_comb_apply (L i) a b hab p y]
  cases hσ : σ i <;> simp only [hσ] at hpi hyi ⊢
  · nlinarith
  · rw [hpi, hyi]; ring
  · nlinarith

lemma closedCell_convex {M : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : Fin M → E →ᵃ[ℝ] ℝ) (σ : Fin M → Ordering) :
    Convex ℝ (closedCell L σ) := by
  intro x hx y hy a b ha hb hab i
  have hxi := hx i
  have hyi := hy i
  rw [affine_comb_apply (L i) a b hab x y]
  cases hσ : σ i <;> simp only [hσ] at hxi hyi ⊢
  · nlinarith
  · rw [hxi, hyi]; ring
  · nlinarith

lemma mem_openCell_finset_sum {M : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {L : Fin M → E →ᵃ[ℝ] ℝ} {σ : Fin M → Ordering} {s : Finset E} {w : E → ℝ}
    (hw0 : ∀ v ∈ s, 0 ≤ w v) (hw1 : ∑ v ∈ s, w v = 1)
    (hs : ∀ v ∈ s, v ∈ closedCell L σ)
    (hopen : ∃ v₀ ∈ s, 0 < w v₀ ∧ v₀ ∈ openCell L σ) :
    (∑ v ∈ s, w v • v) ∈ openCell L σ := by
  classical
  obtain ⟨v₀, hv₀s, hwv₀, hv₀open⟩ := hopen
  rw [mem_openCell_iff] at hv₀open ⊢
  intro i
  rw [affine_sum_apply (L i) s w (fun v => v) hw1]
  have hpi := hv₀open i
  cases hσ : σ i <;> simp only [hσ] at hpi ⊢
  · have hsplit := (Finset.add_sum_erase s (fun v => w v * L i v) hv₀s).symm
    rw [hsplit]
    have hrest : ∑ v ∈ s.erase v₀, w v * L i v ≤ 0 :=
      Finset.sum_nonpos fun v hv => by
        have hvs := Finset.mem_of_mem_erase hv
        have hvi := hs v hvs i
        simp only [hσ] at hvi
        exact mul_nonpos_of_nonneg_of_nonpos (hw0 v hvs) hvi
    have hneg : w v₀ * L i v₀ < 0 := mul_neg_of_pos_of_neg hwv₀ hpi
    linarith
  · refine Finset.sum_eq_zero fun v hv => ?_
    have hvi := hs v hv i
    simp only [hσ] at hvi
    rw [hvi, mul_zero]
  · have hsplit := (Finset.add_sum_erase s (fun v => w v * L i v) hv₀s).symm
    rw [hsplit]
    have hrest : 0 ≤ ∑ v ∈ s.erase v₀, w v * L i v :=
      Finset.sum_nonneg fun v hv => by
        have hvs := Finset.mem_of_mem_erase hv
        have hvi := hs v hvs i
        simp only [hσ] at hvi
        exact mul_nonneg (hw0 v hvs) hvi
    have hpos : 0 < w v₀ * L i v₀ := mul_pos hwv₀ hpi
    linarith

lemma ray_exit_signVec {M : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {L : Fin M → E →ᵃ[ℝ] ℝ} {σ : Fin M → Ordering} {p y : E}
    (hp : p ∈ openCell L σ) (hy : y ∈ closedCell L σ)
    (hblock : ∃ a : Fin M, (σ a = Ordering.gt ∧ L a y < L a p) ∨
      (σ a = Ordering.lt ∧ L a p < L a y)) :
    ∃ (t : ℝ) (z : E), 1 ≤ t ∧ z = p + t • (y - p) ∧
      z ∈ closedCell L σ ∧ SignLt (signVec L z) σ ∧
      y = (1 - t⁻¹) • p + t⁻¹ • z := by
  classical
  let I : Finset (Fin M) := Finset.univ.filter fun a =>
    (σ a = Ordering.gt ∧ L a y < L a p) ∨ (σ a = Ordering.lt ∧ L a p < L a y)
  have hIne : I.Nonempty := by
    obtain ⟨a, ha⟩ := hblock
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
  let tFun : Fin M → ℝ := fun a => L a p / (L a p - L a y)
  obtain ⟨a₀, ha₀I, ha₀min⟩ := Finset.exists_min_image I tFun hIne
  have ht_ge_one : ∀ a ∈ I, 1 ≤ tFun a := by
    intro a ha
    have hcond := (Finset.mem_filter.mp ha).2
    have hpa := (mem_openCell_iff.mp hp) a
    have hya := hy a
    rcases hcond with ⟨hgt, hlt⟩ | ⟨hlt_s, hgt⟩
    · rw [hgt] at hpa hya
      have hpos : 0 < L a p - L a y := sub_pos.mpr hlt
      dsimp only [tFun]
      rw [one_le_div hpos]
      linarith
    · rw [hlt_s] at hpa hya
      have hneg : L a p - L a y < 0 := sub_neg.mpr hgt
      dsimp only [tFun]
      rw [one_le_div_of_neg hneg]
      linarith
  let t : ℝ := tFun a₀
  have ht1 : 1 ≤ t := ht_ge_one a₀ ha₀I
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  let z : E := p + t • (y - p)
  have hLz : ∀ a : Fin M, L a z = L a p + t * (L a y - L a p) := by
    intro a
    have hz_eq : z = (1 - t) • p + t • y := by
      dsimp only [z]
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [hz_eq, affine_comb_apply (L a) (1 - t) t (by ring) p y]
    ring
  have hz_closed : z ∈ closedCell L σ := by
    intro a
    have hpa := (mem_openCell_iff.mp hp) a
    have hya := hy a
    rw [hLz a]
    cases hσ : σ a <;> simp only [hσ] at hpa hya ⊢
    · by_cases hle : L a y ≤ L a p
      · nlinarith
      · push Not at hle
        have haI : a ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ a, Or.inr ⟨hσ, hle⟩⟩
        have htle : t ≤ L a p / (L a p - L a y) := ha₀min a haI
        have hneg : L a p - L a y < 0 := sub_neg.mpr hle
        have hmul : L a p ≤ t * (L a p - L a y) := (le_div_iff_of_neg hneg).mp htle
        linarith
    · rw [hpa, hya]; ring
    · by_cases hge : L a p ≤ L a y
      · nlinarith
      · push Not at hge
        have haI : a ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ a, Or.inl ⟨hσ, hge⟩⟩
        have htle : t ≤ L a p / (L a p - L a y) := ha₀min a haI
        have hpos : 0 < L a p - L a y := sub_pos.mpr hge
        have hmul : t * (L a p - L a y) ≤ L a p := (le_div_iff₀ hpos).mp htle
        linarith
  have hLa₀ : L a₀ z = 0 := by
    rw [hLz a₀]
    have hcond := (Finset.mem_filter.mp ha₀I).2
    have hne : L a₀ p - L a₀ y ≠ 0 := by
      rcases hcond with ⟨_, hlt⟩ | ⟨_, hgt⟩ <;> linarith
    dsimp only [t, tFun]
    have h1 : L a₀ p / (L a₀ p - L a₀ y) * (L a₀ y - L a₀ p) = -L a₀ p := by
      have : L a₀ y - L a₀ p = -(L a₀ p - L a₀ y) := by ring
      rw [this, mul_neg, div_mul_cancel₀ _ hne]
    linarith
  have hlt_sign : SignLt (signVec L z) σ := by
    refine ⟨signLe_of_mem_closedCell hz_closed, ?_⟩
    intro heq
    have h1 : signVec L z a₀ = Ordering.eq := realSign_eq_eq.mpr hLa₀
    rw [heq] at h1
    rcases (Finset.mem_filter.mp ha₀I).2 with ⟨hgt, _⟩ | ⟨hlt, _⟩
    · rw [hgt] at h1; exact Ordering.noConfusion h1
    · rw [hlt] at h1; exact Ordering.noConfusion h1
  have hy_eq : y = (1 - t⁻¹) • p + t⁻¹ • z := by
    dsimp only [z]
    rw [smul_add, smul_smul, inv_mul_cancel₀ (ne_of_gt htpos), one_smul, sub_smul, one_smul]
    abel
  exact ⟨t, z, ht1, rfl, hz_closed, hlt_sign, hy_eq⟩

lemma exists_blocking_of_bounded {M : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {L : Fin M → E →ᵃ[ℝ] ℝ} {σ : Fin M → Ordering} {A : Set E} {p y : E}
    (hp : p ∈ openCell L σ) (hy : y ∈ closedCell L σ)
    (hA : ∀ t : ℝ, p + t • (y - p) ∈ A)
    (hsep : ∃ a : Fin M, L a y ≠ L a p)
    (hbdd : ∃ B : ℝ, ∀ z ∈ closedCell L σ ∩ A, ∀ a : Fin M, |L a z| ≤ B) :
    ∃ a : Fin M, (σ a = Ordering.gt ∧ L a y < L a p) ∨
      (σ a = Ordering.lt ∧ L a p < L a y) := by
  by_contra hno
  push Not at hno
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨a₀, ha₀⟩ := hsep
  have hray : ∀ t : ℝ, 0 ≤ t → p + t • (y - p) ∈ closedCell L σ := by
    intro t ht a
    have hpa := (mem_openCell_iff.mp hp) a
    have hya := hy a
    have hLa : L a (p + t • (y - p)) = L a p + t * (L a y - L a p) := by
      have hEq : p + t • (y - p) = (1 - t) • p + t • y := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [hEq, affine_comb_apply (L a) (1 - t) t (by ring) p y]; ring
    rw [hLa]
    cases hσ : σ a <;> simp only [hσ] at hpa hya ⊢
    · have hle : L a y ≤ L a p := (hno a).2 hσ
      nlinarith
    · rw [hpa, hya]; ring
    · have hge : L a p ≤ L a y := (hno a).1 hσ
      nlinarith
  have hd_pos : 0 < |L a₀ y - L a₀ p| := abs_pos.mpr (sub_ne_zero.mpr ha₀)
  let t : ℝ := (|L a₀ p| + max B 0 + 1) / |L a₀ y - L a₀ p|
  have ht0 : 0 ≤ t := div_nonneg (by linarith [abs_nonneg (L a₀ p), le_max_right B 0]) hd_pos.le
  have hmem : p + t • (y - p) ∈ closedCell L σ ∩ A := ⟨hray t ht0, hA t⟩
  have hbd := hB _ hmem a₀
  have hLa : L a₀ (p + t • (y - p)) = L a₀ p + t * (L a₀ y - L a₀ p) := by
    have hEq : p + t • (y - p) = (1 - t) • p + t • y := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [hEq, affine_comb_apply (L a₀) (1 - t) t (by ring) p y]; ring
  rw [hLa] at hbd
  have htri : |t * (L a₀ y - L a₀ p)| - |L a₀ p| ≤ |L a₀ p + t * (L a₀ y - L a₀ p)| := by
    have := abs_sub_abs_le_abs_sub (t * (L a₀ y - L a₀ p)) (-L a₀ p)
    simpa [sub_neg_eq_add, abs_neg, add_comm] using this
  have hmul : |t * (L a₀ y - L a₀ p)| = |L a₀ p| + max B 0 + 1 := by
    rw [abs_mul, abs_of_nonneg ht0]
    dsimp only [t]
    exact div_mul_cancel₀ _ (ne_of_gt hd_pos)
  linarith [le_max_left B 0]

lemma ray_uniqueness_signCell {M : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {L : Fin M → E →ᵃ[ℝ] ℝ} {σ : Fin M → Ordering} {p z₁ z₂ : E} {a₁ a₂ : ℝ}
    (hp : p ∈ openCell L σ)
    (hz₁c : z₁ ∈ closedCell L σ) (hz₂c : z₂ ∈ closedCell L σ)
    (hz₁no : z₁ ∉ openCell L σ) (hz₂no : z₂ ∉ openCell L σ)
    (ha₁ : a₁ ∈ Set.Icc (0 : ℝ) 1) (ha₂ : a₂ ∈ Set.Icc (0 : ℝ) 1)
    (heq : a₁ • p + (1 - a₁) • z₁ = a₂ • p + (1 - a₂) • z₂) :
    a₁ = a₂ ∧ (a₁ < 1 → z₁ = z₂) := by
  have hno_lt : ∀ {c₁ c₂ : ℝ} {u₁ u₂ : E},
      u₁ ∈ closedCell L σ → u₂ ∈ closedCell L σ → u₁ ∉ openCell L σ →
      c₁ ∈ Set.Icc (0 : ℝ) 1 → c₂ ∈ Set.Icc (0 : ℝ) 1 →
      c₁ < c₂ → c₁ • p + (1 - c₁) • u₁ = c₂ • p + (1 - c₂) • u₂ → False := by
    intro c₁ c₂ u₁ u₂ _ hu₂c hu₁no hc₁ hc₂ hlt heq'
    have hpos : 0 < 1 - c₁ := by linarith [hc₂.2]
    have hu₁_eq : u₁ = ((c₂ - c₁) / (1 - c₁)) • p + ((1 - c₂) / (1 - c₁)) • u₂ := by
      have h1 : (1 - c₁) • u₁ = (c₂ - c₁) • p + (1 - c₂) • u₂ := by
        have := congr_arg (fun v => v - c₁ • p) heq'
        rw [add_sub_cancel_left] at this
        rw [this]
        module
      have h2 := congr_arg (fun v => (1 - c₁)⁻¹ • v) h1
      rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hpos), one_smul, smul_add, smul_smul, smul_smul] at h2
      simpa only [div_eq_inv_mul] using h2
    have hmem := mem_openCell_convex_combo hp hu₂c
      (div_pos (sub_pos.mpr hlt) hpos)
      (div_nonneg (sub_nonneg.mpr hc₂.2) hpos.le)
      (by field_simp; ring)
    rw [← hu₁_eq] at hmem
    exact hu₁no hmem
  have ha_eq : a₁ = a₂ := by
    rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
    · exact (hno_lt hz₁c hz₂c hz₁no ha₁ ha₂ hlt heq).elim
    · rfl
    · exact (hno_lt hz₂c hz₁c hz₂no ha₂ ha₁ hgt heq.symm).elim
  refine ⟨ha_eq, fun hlt1 => ?_⟩
  subst ha_eq
  have h1 : (1 - a₁) • z₁ = (1 - a₁) • z₂ := by
    have := congr_arg (fun v => v - a₁ • p) heq
    simpa only [add_sub_cancel_left] using this
  have hpos : 1 - a₁ ≠ 0 := ne_of_gt (sub_pos.mpr hlt1)
  have h2 := congr_arg (fun v => (1 - a₁)⁻¹ • v) h1
  simpa only [smul_smul, inv_mul_cancel₀ hpos, one_smul] using h2

lemma affineIndependent_of_signChain {M : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    [DecidableEq E] {L : Fin M → E →ᵃ[ℝ] ℝ} {C : Finset (Fin M → Ordering)}
    (hC : IsSignChain C) {b : (Fin M → Ordering) → E}
    (hb : ∀ σ ∈ C, b σ ∈ openCell L σ) :
    AffineIndependent ℝ (fun v : C.image b => (v : E)) := by
  classical
  have hb_inj : Set.InjOn b (C : Set (Fin M → Ordering)) := by
    intro σ₁ h₁ σ₂ h₂ heq
    have hmem1 : b σ₁ ∈ openCell L σ₁ := hb σ₁ h₁
    have hmem2 : b σ₁ ∈ openCell L σ₂ := heq ▸ hb σ₂ h₂
    exact hmem1.symm.trans hmem2
  rw [affineIndependent_iff_of_fintype]
  intro w hw0 hsum
  have haux : ∀ (n : ℕ) (S : Finset (Fin M → Ordering)), S.card = n →
      IsSignChain S → (∀ σ ∈ S, b σ ∈ openCell L σ) →
      ∀ (w : E → ℝ), (∑ σ ∈ S, w (b σ) = 0) → (∑ σ ∈ S, w (b σ) • b σ = 0) →
      ∀ σ ∈ S, w (b σ) = 0 := by
    intro n
    induction n with
    | zero =>
      intro S hcard _ _ _ _ _ σ hσ
      rw [Finset.card_eq_zero.mp hcard] at hσ
      exact (Finset.notMem_empty σ hσ).elim
    | succ n ih =>
      intro S hcard hS hbS w hwS hsumS
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨σm, hσmS, hmax⟩ := hS.exists_max hSne
      let S' := S.erase σm
      have hS'card : S'.card = n := by
        rw [Finset.card_erase_of_mem hσmS, hcard]; omega
      have hwσm : w (b σm) = 0 := by
        by_cases hS'ne : S'.Nonempty
        · obtain ⟨τm, hτmS', hmax'⟩ := IsSignChain.exists_max
            (fun a ha c hc => hS a (Finset.mem_of_mem_erase ha) c (Finset.mem_of_mem_erase hc)) hS'ne
          have hlt : SignLt τm σm :=
            ⟨hmax τm (Finset.mem_of_mem_erase hτmS'), Finset.ne_of_mem_erase hτmS'⟩
          have hex_a : ∃ a : Fin M, τm a = Ordering.eq ∧ σm a ≠ Ordering.eq := by
            by_contra hno
            push Not at hno
            apply hlt.2
            funext a
            rcases hlt.1 a with hτ | hτ
            · rw [hτ, hno a hτ]
            · exact hτ
          obtain ⟨a, haτ, haσ⟩ := hex_a
          have hzero_rest : ∀ σ ∈ S', L a (b σ) = 0 := by
            intro σ hσ
            have hle := hmax' σ hσ
            have hσa : σ a = Ordering.eq := by
              rcases hle a with h | h
              · exact h
              · rwa [haτ] at h
            have hopen := (mem_openCell_iff.mp (hbS σ (Finset.mem_of_mem_erase hσ))) a
            rwa [hσa] at hopen
          have hne_top : L a (b σm) ≠ 0 := by
            have hopen := (mem_openCell_iff.mp (hbS σm hσmS)) a
            cases hσa : σm a
            · rw [hσa] at hopen; exact ne_of_lt hopen
            · exact (haσ hσa).elim
            · rw [hσa] at hopen; exact ne_of_gt hopen
          have hLa0 : ∑ σ ∈ S, w (b σ) * L a (b σ) = 0 := by
            rw [← affine_sum_zero_apply (L a) S (fun σ => w (b σ)) b hwS, hsumS, map_zero]
          rw [← Finset.add_sum_erase S _ hσmS] at hLa0
          have hrest0 : ∑ σ ∈ S', w (b σ) * L a (b σ) = 0 :=
            Finset.sum_eq_zero fun σ hσ => by rw [hzero_rest σ hσ, mul_zero]
          rw [hrest0, add_zero] at hLa0
          exact (mul_eq_zero.mp hLa0).resolve_right hne_top
        · rw [Finset.not_nonempty_iff_eq_empty] at hS'ne
          have hSing : S = {σm} := by
            ext σ
            simp only [Finset.mem_singleton]
            constructor
            · intro hσ
              by_contra hne
              have : σ ∈ S' := Finset.mem_erase.mpr ⟨hne, hσ⟩
              rw [hS'ne] at this
              exact Finset.notMem_empty σ this
            · rintro rfl; exact hσmS
          rw [hSing, Finset.sum_singleton] at hwS
          exact hwS
      have hwS' : ∑ σ ∈ S', w (b σ) = 0 := by
        rw [← Finset.add_sum_erase S _ hσmS, hwσm, zero_add] at hwS
        exact hwS
      have hsumS' : ∑ σ ∈ S', w (b σ) • b σ = 0 := by
        rw [← Finset.add_sum_erase S _ hσmS, hwσm, zero_smul, zero_add] at hsumS
        exact hsumS
      intro σ hσS
      by_cases hσeq : σ = σm
      · rwa [hσeq]
      · exact ih S' hS'card
          (fun a ha c hc => hS a (Finset.mem_of_mem_erase ha) c (Finset.mem_of_mem_erase hc))
          (fun a ha => hbS a (Finset.mem_of_mem_erase ha))
          w hwS' hsumS' σ (Finset.mem_erase.mpr ⟨hσeq, hσS⟩)
  let wExt : E → ℝ := fun v => if hv : v ∈ C.image b then w ⟨v, hv⟩ else 0
  have hw_eq : ∀ (σ : Fin M → Ordering) (hσ : σ ∈ C),
      wExt (b σ) = w ⟨b σ, Finset.mem_image_of_mem b hσ⟩ := fun σ hσ =>
    dif_pos (Finset.mem_image_of_mem b hσ)
  have hsum_w : ∑ σ ∈ C, wExt (b σ) = 0 := by
    have h1 := Finset.sum_image (f := wExt) (g := b) (s := C) (fun a ha c hc h => hb_inj ha hc h)
    rw [← h1]
    have h2 : ∑ v ∈ C.image b, wExt v = ∑ v : C.image b, w v := by
      rw [← Finset.sum_attach (C.image b) wExt]
      refine Finset.sum_congr rfl fun v _ => dif_pos v.2
    rw [h2, hw0]
  have hsum_v : ∑ σ ∈ C, wExt (b σ) • b σ = 0 := by
    have h1 := Finset.sum_image (f := fun v => wExt v • v) (g := b) (s := C)
      (fun a ha c hc h => hb_inj ha hc h)
    rw [← h1]
    have h2 : ∑ v ∈ C.image b, wExt v • v = ∑ v : C.image b, w v • (v : E) := by
      rw [← Finset.sum_attach (C.image b) (fun v => wExt v • v)]
      refine Finset.sum_congr rfl fun v _ => by dsimp only [wExt]; rw [dif_pos v.2]
    rw [h2]
    have hlin := Finset.weightedVSub_eq_linear_combination (Finset.univ : Finset (C.image b))
      (p := fun v : C.image b => (v : E)) hw0
    rw [← hlin]
    exact hsum
  intro ⟨v, hv⟩
  obtain ⟨σ, hσC, rfl⟩ := Finset.mem_image.mp hv
  have h0 := haux C.card C rfl hC hb wExt hsum_w hsum_v σ hσC
  dsimp only [wExt] at h0
  rwa [dif_pos hv] at h0

/-- Generic barycentric subdivision theorem for a bounded sign-vector subcomplex `T ⊆ A`. -/
lemma barycentric_sign_covering {M : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    [DecidableEq E] {L : Fin M → E →ᵃ[ℝ] ℝ} {A T : Set E}
    (hTA : T ⊆ A)
    (hA_aff : ∀ p ∈ A, ∀ y ∈ A, ∀ t : ℝ, p + t • (y - p) ∈ A)
    (hsep : ∀ x ∈ A, ∀ y ∈ A, (∀ a : Fin M, L a x = L a y) → x = y)
    (hbdd : ∃ B : ℝ, ∀ z ∈ T, ∀ a : Fin M, |L a z| ≤ B)
    (hcell : ∀ σ, (openCell L σ ∩ T).Nonempty → closedCell L σ ∩ A ⊆ T)
    (b : (Fin M → Ordering) → E)
    (hb : ∀ σ, (openCell L σ ∩ T).Nonempty → b σ ∈ openCell L σ ∩ T) :
    ∀ y ∈ T, ∃ C : Finset (Fin M → Ordering),
      C.Nonempty ∧ IsSignChain C ∧
      (∀ σ ∈ C, (openCell L σ ∩ T).Nonempty) ∧
      (∀ σ ∈ C, SignLe σ (signVec L y)) ∧
      y ∈ convexHull ℝ ((C.image b : Finset E) : Set E) := by
  classical
  have haux : ∀ (k : ℕ) (y : E), y ∈ T → signCard (signVec L y) ≤ k →
      ∃ C : Finset (Fin M → Ordering),
        C.Nonempty ∧ IsSignChain C ∧
        (∀ σ ∈ C, (openCell L σ ∩ T).Nonempty) ∧
        (∀ σ ∈ C, SignLe σ (signVec L y)) ∧
        y ∈ convexHull ℝ ((C.image b : Finset E) : Set E) := by
    intro k
    induction k with
    | zero =>
      intro y hyT hcard
      set σ := signVec L y
      have hne : (openCell L σ ∩ T).Nonempty := ⟨y, rfl, hyT⟩
      have hbp := hb σ hne
      have hy_eq : y = b σ := by
        refine hsep y (hTA hyT) (b σ) (hTA hbp.2) fun a => ?_
        have hσa : σ a = Ordering.eq := by
          by_contra hne_eq
          have hmem : a ∈ Finset.univ.filter (fun i => σ i ≠ Ordering.eq) := by simp [hne_eq]
          have hpos : 0 < signCard σ := Finset.card_pos.mpr ⟨a, hmem⟩
          omega
        have h1 := (mem_openCell_iff.mp (show y ∈ openCell L σ from rfl)) a
        have h2 := (mem_openCell_iff.mp hbp.1) a
        simp only [hσa] at h1 h2
        rw [h1, h2]
      refine ⟨{σ}, Finset.singleton_nonempty σ, fun _ h₁ _ h₂ => by
        rw [Finset.mem_singleton.mp h₁, Finset.mem_singleton.mp h₂]; exact Or.inl (signLe_refl _),
        fun τ hτ => by rw [Finset.mem_singleton.mp hτ]; exact hne,
        fun τ hτ => by rw [Finset.mem_singleton.mp hτ]; exact signLe_refl _, ?_⟩
      rw [hy_eq, Finset.image_singleton, Finset.coe_singleton]
      exact subset_convexHull ℝ _ (Set.mem_singleton _)
    | succ k ih =>
      intro y hyT hcard
      set σ := signVec L y
      have hne : (openCell L σ ∩ T).Nonempty := ⟨y, rfl, hyT⟩
      have hbp := hb σ hne
      by_cases hyb : y = b σ
      · refine ⟨{σ}, Finset.singleton_nonempty σ, fun _ h₁ _ h₂ => by
          rw [Finset.mem_singleton.mp h₁, Finset.mem_singleton.mp h₂]; exact Or.inl (signLe_refl _),
          fun τ hτ => by rw [Finset.mem_singleton.mp hτ]; exact hne,
          fun τ hτ => by rw [Finset.mem_singleton.mp hτ]; exact signLe_refl _, ?_⟩
        rw [hyb, Finset.image_singleton, Finset.coe_singleton]
        exact subset_convexHull ℝ _ (Set.mem_singleton _)
      · have hsep_y : ∃ a : Fin M, L a y ≠ L a (b σ) := by
          by_contra hall
          push Not at hall
          exact hyb (hsep y (hTA hyT) (b σ) (hTA hbp.2) hall)
        have hbdd_cell : ∃ B : ℝ, ∀ z ∈ closedCell L σ ∩ A, ∀ a : Fin M, |L a z| ≤ B := by
          obtain ⟨B, hB⟩ := hbdd
          exact ⟨B, fun z hz => hB z (hcell σ hne hz)⟩
        have hblock := exists_blocking_of_bounded hbp.1 (mem_closedCell_of_mem_openCell rfl)
          (hA_aff (b σ) (hTA hbp.2) y (hTA hyT)) hsep_y hbdd_cell
        obtain ⟨t, z, ht1, hz_def, hz_closed, hz_lt, hy_eq⟩ :=
          ray_exit_signVec hbp.1 (mem_closedCell_of_mem_openCell rfl) hblock
        have hzA : z ∈ A := hz_def ▸ hA_aff (b σ) (hTA hbp.2) y (hTA hyT) t
        have hzT : z ∈ T := hcell σ hne ⟨hz_closed, hzA⟩
        have hz_card : signCard (signVec L z) ≤ k := by
          have := signCard_lt_of_signLt hz_lt
          omega
        obtain ⟨C', hC'ne, hC'chain, hC'val, hC'le, hz_hull⟩ := ih z hzT hz_card
        refine ⟨insert σ C', Finset.insert_nonempty σ C', ?_, ?_, ?_, ?_⟩
        · intro τ₁ h₁ τ₂ h₂
          rcases Finset.mem_insert.mp h₁ with rfl | h₁'
          · rcases Finset.mem_insert.mp h₂ with rfl | h₂'
            · exact Or.inl (signLe_refl _)
            · exact Or.inr (signLe_trans (hC'le τ₂ h₂') hz_lt.1)
          · rcases Finset.mem_insert.mp h₂ with rfl | h₂'
            · exact Or.inl (signLe_trans (hC'le τ₁ h₁') hz_lt.1)
            · exact hC'chain τ₁ h₁' τ₂ h₂'
        · intro τ hτ
          rcases Finset.mem_insert.mp hτ with rfl | hτ'
          · exact hne
          · exact hC'val τ hτ'
        · intro τ hτ
          rcases Finset.mem_insert.mp hτ with rfl | hτ'
          · exact signLe_refl _
          · exact signLe_trans (hC'le τ hτ') hz_lt.1
        · have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
          have hinv_le : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1
          have hb_mem : b σ ∈ convexHull ℝ (((insert σ C').image b : Finset E) : Set E) :=
            subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem b (Finset.mem_insert_self σ C')))
          have hz_mem : z ∈ convexHull ℝ (((insert σ C').image b : Finset E) : Set E) :=
            convexHull_mono (Finset.coe_subset.mpr (Finset.image_subset_image (Finset.subset_insert σ C'))) hz_hull
          rw [hy_eq]
          exact convex_convexHull ℝ _ hb_mem hz_mem (sub_nonneg.mpr hinv_le)
            (inv_nonneg.mpr htpos.le) (by ring)
  intro y hyT
  exact haux (signCard (signVec L y)) y hyT le_rfl

lemma barycentric_sign_unique {M : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {L : Fin M → E →ᵃ[ℝ] ℝ} {b : (Fin M → Ordering) → E}
    (n : ℕ) :
    ∀ {C₁ C₂ : Finset (Fin M → Ordering)}, C₁.card + C₂.card ≤ n →
      C₁.Nonempty → C₂.Nonempty →
      IsSignChain C₁ → IsSignChain C₂ →
      (∀ σ ∈ C₁, b σ ∈ openCell L σ) → (∀ σ ∈ C₂, b σ ∈ openCell L σ) →
      ∀ {w₁ w₂ : (Fin M → Ordering) → ℝ},
        (∀ σ ∈ C₁, 0 < w₁ σ) → ∑ σ ∈ C₁, w₁ σ = 1 →
        (∀ σ ∈ C₂, 0 < w₂ σ) → ∑ σ ∈ C₂, w₂ σ = 1 →
        ∑ σ ∈ C₁, w₁ σ • b σ = ∑ σ ∈ C₂, w₂ σ • b σ →
        C₁ = C₂ := by
  classical
  induction n with
  | zero =>
    intro C₁ C₂ hcard hne₁
    have := Finset.card_pos.mpr hne₁
    omega
  | succ n ih =>
    intro C₁ C₂ hcard hne₁ hne₂ hch₁ hch₂ hb₁ hb₂ w₁ w₂ hw₁p hw₁s hw₂p hw₂s hsum
    obtain ⟨σ₁, hσ₁, hmax₁⟩ := hch₁.exists_max hne₁
    obtain ⟨σ₂, hσ₂, hmax₂⟩ := hch₂.exists_max hne₂
    have hy1_open : ∑ σ ∈ C₁, w₁ σ • b σ ∈ openCell L σ₁ := by
      have hb_inj : Set.InjOn b (C₁ : Set (Fin M → Ordering)) := fun a ha c hc heq =>
        (hb₁ a ha).symm.trans (heq ▸ hb₁ c hc)
      let w₁' : E → ℝ := fun v =>
        if h : ∃ σ ∈ C₁, b σ = v then w₁ h.choose else 0
      have hw₁'_eq : ∀ σ ∈ C₁, w₁' (b σ) = w₁ σ := fun σ hσ => by
        have hex : ∃ τ ∈ C₁, b τ = b σ := ⟨σ, hσ, rfl⟩
        simp only [w₁', dif_pos hex]
        congr 1
        exact hb_inj hex.choose_spec.1 hσ hex.choose_spec.2
      have h1 := mem_openCell_finset_sum (L := L) (σ := σ₁) (s := C₁.image b) (w := w₁')
        (fun v hv => by
          obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hv
          rw [hw₁'_eq σ hσ]; exact (hw₁p σ hσ).le)
        (by
          rw [Finset.sum_image (fun a ha c hc h => hb_inj ha hc h)]
          rw [Finset.sum_congr rfl fun σ hσ => hw₁'_eq σ hσ, hw₁s])
        (fun v hv => by
          obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hv
          exact closedCell_mono (hmax₁ σ hσ) (mem_closedCell_of_mem_openCell (hb₁ σ hσ)))
        ⟨b σ₁, Finset.mem_image_of_mem b hσ₁, by rw [hw₁'_eq σ₁ hσ₁]; exact hw₁p σ₁ hσ₁, hb₁ σ₁ hσ₁⟩
      rw [Finset.sum_image (fun a ha c hc h => hb_inj ha hc h)] at h1
      have hcongr : ∑ σ ∈ C₁, w₁' (b σ) • b σ = ∑ σ ∈ C₁, w₁ σ • b σ :=
        Finset.sum_congr rfl fun σ hσ => by rw [hw₁'_eq σ hσ]
      rwa [hcongr] at h1
    have hy2_open : ∑ σ ∈ C₂, w₂ σ • b σ ∈ openCell L σ₂ := by
      have hb_inj : Set.InjOn b (C₂ : Set (Fin M → Ordering)) := fun a ha c hc heq =>
        (hb₂ a ha).symm.trans (heq ▸ hb₂ c hc)
      let w₂' : E → ℝ := fun v =>
        if h : ∃ σ ∈ C₂, b σ = v then w₂ h.choose else 0
      have hw₂'_eq : ∀ σ ∈ C₂, w₂' (b σ) = w₂ σ := fun σ hσ => by
        have hex : ∃ τ ∈ C₂, b τ = b σ := ⟨σ, hσ, rfl⟩
        simp only [w₂', dif_pos hex]
        congr 1
        exact hb_inj hex.choose_spec.1 hσ hex.choose_spec.2
      have h2 := mem_openCell_finset_sum (L := L) (σ := σ₂) (s := C₂.image b) (w := w₂')
        (fun v hv => by
          obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hv
          rw [hw₂'_eq σ hσ]; exact (hw₂p σ hσ).le)
        (by
          rw [Finset.sum_image (fun a ha c hc h => hb_inj ha hc h)]
          rw [Finset.sum_congr rfl fun σ hσ => hw₂'_eq σ hσ, hw₂s])
        (fun v hv => by
          obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hv
          exact closedCell_mono (hmax₂ σ hσ) (mem_closedCell_of_mem_openCell (hb₂ σ hσ)))
        ⟨b σ₂, Finset.mem_image_of_mem b hσ₂, by rw [hw₂'_eq σ₂ hσ₂]; exact hw₂p σ₂ hσ₂, hb₂ σ₂ hσ₂⟩
      rw [Finset.sum_image (fun a ha c hc h => hb_inj ha hc h)] at h2
      have hcongr : ∑ σ ∈ C₂, w₂' (b σ) • b σ = ∑ σ ∈ C₂, w₂ σ • b σ :=
        Finset.sum_congr rfl fun σ hσ => by rw [hw₂'_eq σ hσ]
      rwa [hcongr] at h2
    have hσeq : σ₁ = σ₂ := hy1_open.symm.trans (hsum ▸ hy2_open)
    subst hσeq
    let C₁' := C₁.erase σ₁
    let C₂' := C₂.erase σ₁
    by_cases h1e : C₁'.Nonempty
    · by_cases h2e : C₂'.Nonempty
      · have hw1_lt1 : w₁ σ₁ < 1 := by
          have hsplit := (Finset.add_sum_erase C₁ w₁ hσ₁).symm
          have hpos : 0 < ∑ σ ∈ C₁', w₁ σ :=
            Finset.sum_pos (fun σ hσ => hw₁p σ (Finset.mem_of_mem_erase hσ)) h1e
          linarith
        have hw2_lt1 : w₂ σ₁ < 1 := by
          have hsplit := (Finset.add_sum_erase C₂ w₂ hσ₂).symm
          have hpos : 0 < ∑ σ ∈ C₂', w₂ σ :=
            Finset.sum_pos (fun σ hσ => hw₂p σ (Finset.mem_of_mem_erase hσ)) h2e
          linarith
        let z₁ : E := (1 - w₁ σ₁)⁻¹ • ∑ σ ∈ C₁', w₁ σ • b σ
        let z₂ : E := (1 - w₂ σ₁)⁻¹ • ∑ σ ∈ C₂', w₂ σ • b σ
        have hsum1_eq : ∑ σ ∈ C₁, w₁ σ • b σ = w₁ σ₁ • b σ₁ + (1 - w₁ σ₁) • z₁ := by
          rw [← Finset.add_sum_erase C₁ _ hσ₁]
          dsimp only [z₁]
          rw [smul_smul, mul_inv_cancel₀ (ne_of_gt (sub_pos.mpr hw1_lt1)), one_smul]
        have hsum2_eq : ∑ σ ∈ C₂, w₂ σ • b σ = w₂ σ₁ • b σ₁ + (1 - w₂ σ₁) • z₂ := by
          rw [← Finset.add_sum_erase C₂ _ hσ₂]
          dsimp only [z₂]
          rw [smul_smul, mul_inv_cancel₀ (ne_of_gt (sub_pos.mpr hw2_lt1)), one_smul]
        have hrem1_sum : ∑ σ ∈ C₁', (1 - w₁ σ₁)⁻¹ * w₁ σ = 1 := by
          rw [← Finset.mul_sum]
          have : ∑ σ ∈ C₁', w₁ σ = 1 - w₁ σ₁ := by
            have := (Finset.add_sum_erase C₁ w₁ hσ₁).symm; linarith
          rw [this, inv_mul_cancel₀ (ne_of_gt (sub_pos.mpr hw1_lt1))]
        have hrem2_sum : ∑ σ ∈ C₂', (1 - w₂ σ₁)⁻¹ * w₂ σ = 1 := by
          rw [← Finset.mul_sum]
          have : ∑ σ ∈ C₂', w₂ σ = 1 - w₂ σ₁ := by
            have := (Finset.add_sum_erase C₂ w₂ hσ₂).symm; linarith
          rw [this, inv_mul_cancel₀ (ne_of_gt (sub_pos.mpr hw2_lt1))]
        have hz1_eq : z₁ = ∑ σ ∈ C₁', ((1 - w₁ σ₁)⁻¹ * w₁ σ) • b σ := by
          dsimp only [z₁]; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun _ _ => by rw [mul_smul]
        have hz2_eq : z₂ = ∑ σ ∈ C₂', ((1 - w₂ σ₁)⁻¹ * w₂ σ) • b σ := by
          dsimp only [z₂]; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun _ _ => by rw [mul_smul]
        obtain ⟨τ₁, hτ₁, hmax₁'⟩ := IsSignChain.exists_max
          (fun a ha c hc => hch₁ a (Finset.mem_of_mem_erase ha) c (Finset.mem_of_mem_erase hc)) h1e
        obtain ⟨τ₂, hτ₂, hmax₂'⟩ := IsSignChain.exists_max
          (fun a ha c hc => hch₂ a (Finset.mem_of_mem_erase ha) c (Finset.mem_of_mem_erase hc)) h2e
        have hz1_open : z₁ ∈ openCell L τ₁ := by
          rw [hz1_eq]
          have hb_inj : Set.InjOn b (C₁' : Set (Fin M → Ordering)) := fun a ha c hc heq =>
            (hb₁ a (Finset.mem_of_mem_erase ha)).symm.trans (heq ▸ hb₁ c (Finset.mem_of_mem_erase hc))
          let ww : E → ℝ := fun v => if h : ∃ σ ∈ C₁', b σ = v then (1 - w₁ σ₁)⁻¹ * w₁ h.choose else 0
          have hww : ∀ σ ∈ C₁', ww (b σ) = (1 - w₁ σ₁)⁻¹ * w₁ σ := fun σ hσ => by
            have hex : ∃ τ ∈ C₁', b τ = b σ := ⟨σ, hσ, rfl⟩
            simp only [ww, dif_pos hex]; congr 2; exact hb_inj hex.choose_spec.1 hσ hex.choose_spec.2
          have hres := mem_openCell_finset_sum (L := L) (σ := τ₁) (s := C₁'.image b) (w := ww)
            (fun v hv => by
              obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hv
              rw [hww σ hσ]
              exact mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hw1_lt1).le)
                (hw₁p σ (Finset.mem_of_mem_erase hσ)).le)
            (by
              rw [Finset.sum_image (fun a ha c hc h => hb_inj ha hc h)]
              rw [Finset.sum_congr rfl fun σ hσ => hww σ hσ, hrem1_sum])
            (fun v hv => by
              obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hv
              exact closedCell_mono (hmax₁' σ hσ)
                (mem_closedCell_of_mem_openCell (hb₁ σ (Finset.mem_of_mem_erase hσ))))
            ⟨b τ₁, Finset.mem_image_of_mem b hτ₁, by
              rw [hww τ₁ hτ₁]
              exact mul_pos (inv_pos.mpr (sub_pos.mpr hw1_lt1))
                (hw₁p τ₁ (Finset.mem_of_mem_erase hτ₁)),
              hb₁ τ₁ (Finset.mem_of_mem_erase hτ₁)⟩
          rw [Finset.sum_image (fun a ha c hc h => hb_inj ha hc h)] at hres
          have hcongr : ∑ σ ∈ C₁', ww (b σ) • b σ = ∑ σ ∈ C₁', ((1 - w₁ σ₁)⁻¹ * w₁ σ) • b σ :=
            Finset.sum_congr rfl fun σ hσ => by rw [hww σ hσ]
          rwa [hcongr] at hres
        have hz2_open : z₂ ∈ openCell L τ₂ := by
          rw [hz2_eq]
          have hb_inj : Set.InjOn b (C₂' : Set (Fin M → Ordering)) := fun a ha c hc heq =>
            (hb₂ a (Finset.mem_of_mem_erase ha)).symm.trans (heq ▸ hb₂ c (Finset.mem_of_mem_erase hc))
          let ww : E → ℝ := fun v => if h : ∃ σ ∈ C₂', b σ = v then (1 - w₂ σ₁)⁻¹ * w₂ h.choose else 0
          have hww : ∀ σ ∈ C₂', ww (b σ) = (1 - w₂ σ₁)⁻¹ * w₂ σ := fun σ hσ => by
            have hex : ∃ τ ∈ C₂', b τ = b σ := ⟨σ, hσ, rfl⟩
            simp only [ww, dif_pos hex]; congr 2; exact hb_inj hex.choose_spec.1 hσ hex.choose_spec.2
          have hres := mem_openCell_finset_sum (L := L) (σ := τ₂) (s := C₂'.image b) (w := ww)
            (fun v hv => by
              obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hv
              rw [hww σ hσ]
              exact mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hw2_lt1).le)
                (hw₂p σ (Finset.mem_of_mem_erase hσ)).le)
            (by
              rw [Finset.sum_image (fun a ha c hc h => hb_inj ha hc h)]
              rw [Finset.sum_congr rfl fun σ hσ => hww σ hσ, hrem2_sum])
            (fun v hv => by
              obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hv
              exact closedCell_mono (hmax₂' σ hσ)
                (mem_closedCell_of_mem_openCell (hb₂ σ (Finset.mem_of_mem_erase hσ))))
            ⟨b τ₂, Finset.mem_image_of_mem b hτ₂, by
              rw [hww τ₂ hτ₂]
              exact mul_pos (inv_pos.mpr (sub_pos.mpr hw2_lt1))
                (hw₂p τ₂ (Finset.mem_of_mem_erase hτ₂)),
              hb₂ τ₂ (Finset.mem_of_mem_erase hτ₂)⟩
          rw [Finset.sum_image (fun a ha c hc h => hb_inj ha hc h)] at hres
          have hcongr : ∑ σ ∈ C₂', ww (b σ) • b σ = ∑ σ ∈ C₂', ((1 - w₂ σ₁)⁻¹ * w₂ σ) • b σ :=
            Finset.sum_congr rfl fun σ hσ => by rw [hww σ hσ]
          rwa [hcongr] at hres
        have hz1_c : z₁ ∈ closedCell L σ₁ :=
          closedCell_mono (hmax₁ τ₁ (Finset.mem_of_mem_erase hτ₁))
            (mem_closedCell_of_mem_openCell hz1_open)
        have hz2_c : z₂ ∈ closedCell L σ₁ :=
          closedCell_mono (hmax₂ τ₂ (Finset.mem_of_mem_erase hτ₂))
            (mem_closedCell_of_mem_openCell hz2_open)
        have hz1_no : z₁ ∉ openCell L σ₁ := fun h =>
          Finset.ne_of_mem_erase hτ₁ (hz1_open.symm.trans h)
        have hz2_no : z₂ ∉ openCell L σ₁ := fun h =>
          Finset.ne_of_mem_erase hτ₂ (hz2_open.symm.trans h)
        have hray := ray_uniqueness_signCell (hb₁ σ₁ hσ₁) hz1_c hz2_c hz1_no hz2_no
          ⟨(hw₁p σ₁ hσ₁).le, hw1_lt1.le⟩ ⟨(hw₂p σ₁ hσ₂).le, hw2_lt1.le⟩
          (by rw [← hsum1_eq, ← hsum2_eq, hsum])
        have hz_eq : z₁ = z₂ := hray.2 hw1_lt1
        rw [hz1_eq, hz2_eq] at hz_eq
        have hcard' : C₁'.card + C₂'.card ≤ n := by
          have hc1 : C₁'.card = C₁.card - 1 := Finset.card_erase_of_mem hσ₁
          have hc2 : C₂'.card = C₂.card - 1 := Finset.card_erase_of_mem hσ₂
          have hp1 : 0 < C₁.card := Finset.card_pos.mpr hne₁
          have hp2 : 0 < C₂.card := Finset.card_pos.mpr hne₂
          omega
        have hC'eq := ih hcard' h1e h2e
          (fun a ha c hc => hch₁ a (Finset.mem_of_mem_erase ha) c (Finset.mem_of_mem_erase hc))
          (fun a ha c hc => hch₂ a (Finset.mem_of_mem_erase ha) c (Finset.mem_of_mem_erase hc))
          (fun a ha => hb₁ a (Finset.mem_of_mem_erase ha))
          (fun a ha => hb₂ a (Finset.mem_of_mem_erase ha))
          (fun σ hσ => mul_pos (inv_pos.mpr (sub_pos.mpr hw1_lt1))
            (hw₁p σ (Finset.mem_of_mem_erase hσ))) hrem1_sum
          (fun σ hσ => mul_pos (inv_pos.mpr (sub_pos.mpr hw2_lt1))
            (hw₂p σ (Finset.mem_of_mem_erase hσ))) hrem2_sum hz_eq
        dsimp only [C₁', C₂'] at hC'eq
        rw [← Finset.insert_erase hσ₁, ← Finset.insert_erase hσ₂, hC'eq]
      · exfalso
        rw [Finset.not_nonempty_iff_eq_empty] at h2e
        have hC2_sing : C₂ = {σ₁} := by
          ext σ; simp only [Finset.mem_singleton]
          exact ⟨fun h => by by_contra hne; exact Finset.notMem_empty σ (h2e ▸ Finset.mem_erase.mpr ⟨hne, h⟩),
            fun h => h ▸ hσ₂⟩
        have hw2_1 : w₂ σ₁ = 1 := by simpa [hC2_sing] using hw₂s
        have hsum2 : ∑ σ ∈ C₂, w₂ σ • b σ = b σ₁ := by simp [hC2_sing, hw2_1]
        have hw1_lt1 : w₁ σ₁ < 1 := by
          have hsplit := (Finset.add_sum_erase C₁ w₁ hσ₁).symm
          have hpos : 0 < ∑ σ ∈ C₁', w₁ σ :=
            Finset.sum_pos (fun σ hσ => hw₁p σ (Finset.mem_of_mem_erase hσ)) h1e
          linarith
        let z₁ : E := (1 - w₁ σ₁)⁻¹ • ∑ σ ∈ C₁', w₁ σ • b σ
        have hsum1_eq : ∑ σ ∈ C₁, w₁ σ • b σ = w₁ σ₁ • b σ₁ + (1 - w₁ σ₁) • z₁ := by
          rw [← Finset.add_sum_erase C₁ _ hσ₁]
          dsimp only [z₁]
          rw [smul_smul, mul_inv_cancel₀ (ne_of_gt (sub_pos.mpr hw1_lt1)), one_smul]
        have hz1_eq_b : z₁ = b σ₁ := by
          have h1 : (1 - w₁ σ₁) • z₁ = (1 - w₁ σ₁) • b σ₁ := by
            have := congr_arg (fun v => v - w₁ σ₁ • b σ₁) (hsum1_eq.symm.trans (hsum.trans hsum2))
            rw [add_sub_cancel_left] at this
            rw [this, sub_smul, one_smul]
          have h2 := congr_arg (fun v => (1 - w₁ σ₁)⁻¹ • v) h1
          simpa only [smul_smul, inv_mul_cancel₀ (ne_of_gt (sub_pos.mpr hw1_lt1)), one_smul] using h2
        obtain ⟨τ₁, hτ₁, hmax₁'⟩ := IsSignChain.exists_max
          (fun a ha c hc => hch₁ a (Finset.mem_of_mem_erase ha) c (Finset.mem_of_mem_erase hc)) h1e
        have hz1_c : z₁ ∈ closedCell L τ₁ := by
          have hrem1_sum : ∑ σ ∈ C₁', (1 - w₁ σ₁)⁻¹ * w₁ σ = 1 := by
            rw [← Finset.mul_sum]
            have : ∑ σ ∈ C₁', w₁ σ = 1 - w₁ σ₁ := by
              have := (Finset.add_sum_erase C₁ w₁ hσ₁).symm; linarith
            rw [this, inv_mul_cancel₀ (ne_of_gt (sub_pos.mpr hw1_lt1))]
          have hz1_s : z₁ = ∑ σ ∈ C₁', ((1 - w₁ σ₁)⁻¹ * w₁ σ) • b σ := by
            dsimp only [z₁]; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun _ _ => by rw [mul_smul]
          rw [hz1_s]
          exact (closedCell_convex L τ₁).sum_mem
            (fun σ hσ => mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hw1_lt1).le)
              (hw₁p σ (Finset.mem_of_mem_erase hσ)).le)
            hrem1_sum
            (fun σ hσ => closedCell_mono (hmax₁' σ hσ)
              (mem_closedCell_of_mem_openCell (hb₁ σ (Finset.mem_of_mem_erase hσ))))
        rw [hz1_eq_b] at hz1_c
        have hle_back : SignLe σ₁ τ₁ := by
          have := signLe_of_mem_closedCell hz1_c
          have hb1' : signVec L (b σ₁) = σ₁ := hb₁ σ₁ hσ₁
          rwa [hb1'] at this
        exact Finset.ne_of_mem_erase hτ₁
          (signLe_antisymm (hmax₁ τ₁ (Finset.mem_of_mem_erase hτ₁)) hle_back)
    · rw [Finset.not_nonempty_iff_eq_empty] at h1e
      have hC1_sing : C₁ = {σ₁} := by
        ext σ; simp only [Finset.mem_singleton]
        exact ⟨fun h => by by_contra hne; exact Finset.notMem_empty σ (h1e ▸ Finset.mem_erase.mpr ⟨hne, h⟩),
          fun h => h ▸ hσ₁⟩
      by_cases h2e : C₂'.Nonempty
      · exfalso
        have hw1_1 : w₁ σ₁ = 1 := by simpa [hC1_sing] using hw₁s
        have hsum1 : ∑ σ ∈ C₁, w₁ σ • b σ = b σ₁ := by simp [hC1_sing, hw1_1]
        have hw2_lt1 : w₂ σ₁ < 1 := by
          have hsplit := (Finset.add_sum_erase C₂ w₂ hσ₂).symm
          have hpos : 0 < ∑ σ ∈ C₂', w₂ σ :=
            Finset.sum_pos (fun σ hσ => hw₂p σ (Finset.mem_of_mem_erase hσ)) h2e
          linarith
        let z₂ : E := (1 - w₂ σ₁)⁻¹ • ∑ σ ∈ C₂', w₂ σ • b σ
        have hsum2_eq : ∑ σ ∈ C₂, w₂ σ • b σ = w₂ σ₁ • b σ₁ + (1 - w₂ σ₁) • z₂ := by
          rw [← Finset.add_sum_erase C₂ _ hσ₂]
          dsimp only [z₂]
          rw [smul_smul, mul_inv_cancel₀ (ne_of_gt (sub_pos.mpr hw2_lt1)), one_smul]
        have hz2_eq_b : z₂ = b σ₁ := by
          have h1 : (1 - w₂ σ₁) • z₂ = (1 - w₂ σ₁) • b σ₁ := by
            have := congr_arg (fun v => v - w₂ σ₁ • b σ₁) (hsum2_eq.symm.trans (hsum.symm.trans hsum1))
            rw [add_sub_cancel_left] at this
            rw [this, sub_smul, one_smul]
          have h2 := congr_arg (fun v => (1 - w₂ σ₁)⁻¹ • v) h1
          simpa only [smul_smul, inv_mul_cancel₀ (ne_of_gt (sub_pos.mpr hw2_lt1)), one_smul] using h2
        obtain ⟨τ₂, hτ₂, hmax₂'⟩ := IsSignChain.exists_max
          (fun a ha c hc => hch₂ a (Finset.mem_of_mem_erase ha) c (Finset.mem_of_mem_erase hc)) h2e
        have hz2_c : z₂ ∈ closedCell L τ₂ := by
          have hrem2_sum : ∑ σ ∈ C₂', (1 - w₂ σ₁)⁻¹ * w₂ σ = 1 := by
            rw [← Finset.mul_sum]
            have : ∑ σ ∈ C₂', w₂ σ = 1 - w₂ σ₁ := by
              have := (Finset.add_sum_erase C₂ w₂ hσ₂).symm; linarith
            rw [this, inv_mul_cancel₀ (ne_of_gt (sub_pos.mpr hw2_lt1))]
          have hz2_s : z₂ = ∑ σ ∈ C₂', ((1 - w₂ σ₁)⁻¹ * w₂ σ) • b σ := by
            dsimp only [z₂]; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun _ _ => by rw [mul_smul]
          rw [hz2_s]
          exact (closedCell_convex L τ₂).sum_mem
            (fun σ hσ => mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hw2_lt1).le)
              (hw₂p σ (Finset.mem_of_mem_erase hσ)).le)
            hrem2_sum
            (fun σ hσ => closedCell_mono (hmax₂' σ hσ)
              (mem_closedCell_of_mem_openCell (hb₂ σ (Finset.mem_of_mem_erase hσ))))
        rw [hz2_eq_b] at hz2_c
        have hle_back : SignLe σ₁ τ₂ := by
          have := signLe_of_mem_closedCell hz2_c
          have hb2' : signVec L (b σ₁) = σ₁ := hb₂ σ₁ hσ₂
          rwa [hb2'] at this
        exact Finset.ne_of_mem_erase hτ₂
          (signLe_antisymm (hmax₂ τ₂ (Finset.mem_of_mem_erase hτ₂)) hle_back)
      · rw [Finset.not_nonempty_iff_eq_empty] at h2e
        have hC2_sing : C₂ = {σ₁} := by
          ext σ; simp only [Finset.mem_singleton]
          exact ⟨fun h => by by_contra hne; exact Finset.notMem_empty σ (h2e ▸ Finset.mem_erase.mpr ⟨hne, h⟩),
            fun h => h ▸ hσ₂⟩
        rw [hC1_sing, hC2_sing]

lemma convexHull_inter_of_unique_pos {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {F : Set (Finset E)}
    (hdown : ∀ {s t : Finset E}, s ∈ F → t ⊆ s → t.Nonempty → t ∈ F)
    (huniq : ∀ {s t : Finset E}, s ∈ F → t ∈ F → ∀ {w₁ w₂ : E → ℝ},
      (∀ v ∈ s, 0 < w₁ v) → ∑ v ∈ s, w₁ v = 1 →
      (∀ v ∈ t, 0 < w₂ v) → ∑ v ∈ t, w₂ v = 1 →
      ∑ v ∈ s, w₁ v • v = ∑ v ∈ t, w₂ v • v → s = t)
    {s t : Finset E} (hs : s ∈ F) (ht : t ∈ F) :
    convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
      convexHull ℝ ((s ∩ t : Finset E) : Set E) := by
  rintro x ⟨hxs, hxt⟩
  rw [Finset.mem_convexHull'] at hxs hxt
  obtain ⟨w₁, hw₁0, hw₁1, hw₁x⟩ := hxs
  obtain ⟨w₂, hw₂0, hw₂1, hw₂x⟩ := hxt
  let s' := s.filter (fun v => 0 < w₁ v)
  let t' := t.filter (fun v => 0 < w₂ v)
  have hs'_sum1 : ∑ v ∈ s', w₁ v = 1 := by
    rw [← hw₁1]
    refine Finset.sum_subset (Finset.filter_subset _ s) fun v hvs hvnot => ?_
    simp only [s', Finset.mem_filter, hvs, true_and, not_lt] at hvnot
    exact le_antisymm hvnot (hw₁0 v hvs)
  have ht'_sum1 : ∑ v ∈ t', w₂ v = 1 := by
    rw [← hw₂1]
    refine Finset.sum_subset (Finset.filter_subset _ t) fun v hvt hvnot => ?_
    simp only [t', Finset.mem_filter, hvt, true_and, not_lt] at hvnot
    exact le_antisymm hvnot (hw₂0 v hvt)
  have hs'_x : ∑ v ∈ s', w₁ v • v = x := by
    rw [← hw₁x]
    refine Finset.sum_subset (Finset.filter_subset _ s) fun v hvs hvnot => ?_
    simp only [s', Finset.mem_filter, hvs, true_and, not_lt] at hvnot
    rw [le_antisymm hvnot (hw₁0 v hvs), zero_smul]
  have ht'_x : ∑ v ∈ t', w₂ v • v = x := by
    rw [← hw₂x]
    refine Finset.sum_subset (Finset.filter_subset _ t) fun v hvt hvnot => ?_
    simp only [t', Finset.mem_filter, hvt, true_and, not_lt] at hvnot
    rw [le_antisymm hvnot (hw₂0 v hvt), zero_smul]
  have hs'_ne : s'.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hs'_sum1
    exact zero_ne_one hs'_sum1
  have ht'_ne : t'.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at ht'_sum1
    exact zero_ne_one ht'_sum1
  have hs'F : s' ∈ F := hdown hs (Finset.filter_subset _ s) hs'_ne
  have ht'F : t' ∈ F := hdown ht (Finset.filter_subset _ t) ht'_ne
  have heq : s' = t' := huniq hs'F ht'F
    (fun v hv => (Finset.mem_filter.mp hv).2) hs'_sum1
    (fun v hv => (Finset.mem_filter.mp hv).2) ht'_sum1
    (hs'_x.trans ht'_x.symm)
  have hsub : s' ⊆ s ∩ t :=
    Finset.subset_inter (Finset.filter_subset _ s) (heq ▸ Finset.filter_subset _ t)
  have hxs' : x ∈ convexHull ℝ (s' : Set E) := by
    rw [Finset.mem_convexHull']
    exact ⟨w₁, fun v hv => (Finset.mem_filter.mp hv).2.le, hs'_sum1, hs'_x⟩
  exact convexHull_mono (Finset.coe_subset.mpr hsub) hxs'

lemma exists_slice_functionals {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℝ) X] (emb : ProperPLEmbedding n X) (m : ℕ) :
    ∃ (M : ℕ) (L : Fin M → (ℕ →₀ ℝ) →ᵃ[ℝ] ℝ) (B : ℝ),
      (∃ a, ∀ z, L a z = z 0 - (m : ℝ)) ∧
      (∃ a, ∀ z, L a z = ((m : ℝ) + 1) - z 0) ∧
      (∀ z₁ z₂ : ℕ →₀ ℝ,
        (∀ t, emb.sliceDim m ≤ t → z₁ t = 0) →
        (∀ t, emb.sliceDim m ≤ t → z₂ t = 0) →
        (∀ a, L a z₁ = L a z₂) → z₁ = z₂) ∧
      (∀ z ∈ emb.Φ '' {x : X | (m : ℝ) ≤ emb.Φ x 0 ∧ emb.Φ x 0 ≤ (m : ℝ) + 1},
        ∀ a, |L a z| ≤ B) ∧
      (∀ σ : Fin M → Ordering,
        (openCell L σ ∩ emb.Φ '' {x : X | (m : ℝ) ≤ emb.Φ x 0 ∧ emb.Φ x 0 ≤ (m : ℝ) + 1}).Nonempty →
        closedCell L σ ∩ {z : ℕ →₀ ℝ | ∀ t, emb.sliceDim m ≤ t → z t = 0} ⊆
          emb.Φ '' {x : X | (m : ℝ) ≤ emb.Φ x 0 ∧ emb.Φ x 0 ≤ (m : ℝ) + 1}) := by
  classical
  let D := emb.sliceDim m
  obtain ⟨r, P, R, hRpos, hPpoly, hPbd, _, hPunion⟩ := emb.slice_polyhedra m
  choose k l c hPeq using hPpoly
  let evalCoord : ℕ → (ℕ →₀ ℝ) →ₗ[ℝ] ℝ := fun t =>
    { toFun := fun z => z t
      map_add' := fun z₁ z₂ => Finsupp.add_apply z₁ z₂ t
      map_smul' := fun r z => Finsupp.smul_apply r z t }
  let projD : (ℕ →₀ ℝ) →ₗ[ℝ] (Fin D → ℝ) :=
    { toFun := fun z i => z i.val
      map_add' := fun z₁ z₂ => by ext i; exact Finsupp.add_apply z₁ z₂ i.val
      map_smul' := fun r z => by ext i; exact Finsupp.smul_apply r z i.val }
  let Idx := Fin 2 ⊕ Fin D ⊕ (Σ j : Fin r, Fin (k j))
  let e : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
  let rawL : Idx → (ℕ →₀ ℝ) →ᵃ[ℝ] ℝ := fun idx =>
    match idx with
    | Sum.inl 0 => (evalCoord 0).toAffineMap - AffineMap.const ℝ (ℕ →₀ ℝ) (m : ℝ)
    | Sum.inl 1 => AffineMap.const ℝ (ℕ →₀ ℝ) ((m : ℝ) + 1) - (evalCoord 0).toAffineMap
    | Sum.inr (Sum.inl i) => (evalCoord i.val).toAffineMap
    | Sum.inr (Sum.inr ⟨j, t⟩) =>
        AffineMap.const ℝ (ℕ →₀ ℝ) (c j t) - ((l j t).comp projD).toAffineMap
  let L : Fin (Fintype.card Idx) → (ℕ →₀ ℝ) →ᵃ[ℝ] ℝ := fun a => rawL (e.symm a)
  have hL_eval : ∀ idx z, L (e idx) z = rawL idx z := fun idx z => by
    simp only [L, Equiv.symm_apply_apply]
  have hbound_each : ∀ a : Fin (Fintype.card Idx), ∃ Ba : ℝ,
      ∀ z ∈ emb.Φ '' {x : X | (m : ℝ) ≤ emb.Φ x 0 ∧ emb.Φ x 0 ≤ (m : ℝ) + 1}, |L a z| ≤ Ba := by
    intro a
    have hzd : ∀ z ∈ emb.Φ '' {x : X | (m : ℝ) ≤ emb.Φ x 0 ∧ emb.Φ x 0 ≤ (m : ℝ) + 1},
        ∀ i : Fin D, |z i.val| ≤ R := by
      rintro z ⟨x, hx, rfl⟩ i
      have hmem : (fun t : Fin D => emb.Φ x t.val) ∈ ⋃ j, P j := by
        rw [hPunion]; exact ⟨x, hx, rfl⟩
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem
      exact (hPbd j _ hj i).le
    have hlin_bd : ∀ (f : (Fin D → ℝ) →ₗ[ℝ] ℝ) (y : Fin D → ℝ),
        (∀ i : Fin D, |y i| ≤ R) → |f y| ≤ (∑ i : Fin D, |f (Pi.single i 1)|) * R := by
      intro f y hy
      have hy_eq : y = ∑ i : Fin D, y i • Pi.single i (1 : ℝ) := by
        ext j
        rw [Finset.sum_apply]
        simp [Pi.single_apply]
      conv_lhs => rw [hy_eq]
      rw [map_sum]
      calc |∑ i : Fin D, f (y i • Pi.single i 1)|
          ≤ ∑ i : Fin D, |f (y i • Pi.single i 1)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin D, |y i| * |f (Pi.single i 1)| := by
            refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, abs_mul]
        _ ≤ ∑ i : Fin D, R * |f (Pi.single i 1)| :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hy i) (abs_nonneg _)
        _ = (∑ i : Fin D, |f (Pi.single i 1)|) * R := by rw [← Finset.mul_sum, mul_comm]
    rcases he : e.symm a with i2 | iD | ⟨j, t⟩
    · fin_cases i2
      · refine ⟨R + |(m : ℝ)|, fun z hz => ?_⟩
        have hEq : L a z = z 0 - (m : ℝ) := by
          simp only [L, he, rawL, AffineMap.coe_sub, LinearMap.coe_toAffineMap,
            AffineMap.const_apply, Pi.sub_apply, evalCoord, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hEq]
        have h0 : |z 0| ≤ R := hzd z hz ⟨0, emb.sliceDim_pos m⟩
        linarith [abs_sub (z 0) (m : ℝ)]
      · refine ⟨|(m : ℝ) + 1| + R, fun z hz => ?_⟩
        have hEq : L a z = ((m : ℝ) + 1) - z 0 := by
          simp only [L, he, rawL, AffineMap.coe_sub, LinearMap.coe_toAffineMap,
            AffineMap.const_apply, Pi.sub_apply, evalCoord, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hEq]
        have h0 : |z 0| ≤ R := hzd z hz ⟨0, emb.sliceDim_pos m⟩
        linarith [abs_sub ((m : ℝ) + 1) (z 0)]
    · refine ⟨R, fun z hz => ?_⟩
      have hEq : L a z = z iD.val := by
        simp only [L, he, rawL, LinearMap.coe_toAffineMap, evalCoord, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hEq]
      exact hzd z hz iD
    · refine ⟨|c j t| + (∑ i : Fin D, |l j t (Pi.single i 1)|) * R, fun z hz => ?_⟩
      have hEq : L a z = c j t - l j t (fun i : Fin D => z i.val) := by
        simp only [L, he, rawL, AffineMap.coe_sub, LinearMap.coe_toAffineMap,
          AffineMap.const_apply, Pi.sub_apply, LinearMap.comp_apply, projD,
          LinearMap.coe_mk, AddHom.coe_mk]
      rw [hEq]
      linarith [abs_sub (c j t) (l j t (fun i : Fin D => z i.val)),
        hlin_bd (l j t) (fun i : Fin D => z i.val) (hzd z hz)]
  choose Ba hBa using hbound_each
  let B : ℝ := Finset.univ.fold max 0 Ba
  refine ⟨Fintype.card Idx, L, B, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨e (Sum.inl 0), fun z => ?_⟩
    rw [hL_eval]
    simp only [rawL, AffineMap.coe_sub, LinearMap.coe_toAffineMap, AffineMap.const_apply,
      Pi.sub_apply, evalCoord, LinearMap.coe_mk, AddHom.coe_mk]
  · refine ⟨e (Sum.inl 1), fun z => ?_⟩
    rw [hL_eval]
    simp only [rawL, AffineMap.coe_sub, LinearMap.coe_toAffineMap, AffineMap.const_apply,
      Pi.sub_apply, evalCoord, LinearMap.coe_mk, AddHom.coe_mk]
  · intro z₁ z₂ hz₁ hz₂ heq
    ext t
    by_cases ht : t < D
    · have := heq (e (Sum.inr (Sum.inl ⟨t, ht⟩)))
      simpa only [hL_eval, rawL, LinearMap.coe_toAffineMap, evalCoord, LinearMap.coe_mk,
        AddHom.coe_mk] using this
    · push Not at ht
      rw [hz₁ t ht, hz₂ t ht]
  · intro z hz a
    exact (hBa a z hz).trans (le_finset_fold_max Finset.univ 0 Ba (Finset.mem_univ a))
  · rintro σ ⟨z₀, hz₀open, x₀, hx₀, rfl⟩ y ⟨hyclosed, hyvanish⟩
    have hmem0 : (fun i : Fin D => emb.Φ x₀ i.val) ∈ ⋃ j, P j := by
      rw [hPunion]; exact ⟨x₀, hx₀, rfl⟩
    obtain ⟨j, hj0⟩ := Set.mem_iUnion.mp hmem0
    have hyPj : (fun i : Fin D => y i.val) ∈ P j := by
      rw [hPeq j, Set.mem_iInter]
      intro t
      have h0t : l j t (fun i : Fin D => emb.Φ x₀ i.val) ≤ c j t := by
        rw [hPeq j, Set.mem_iInter] at hj0; exact hj0 t
      let hidx := e (Sum.inr (Sum.inr ⟨j, t⟩))
      have hval0 : 0 ≤ L hidx (emb.Φ x₀) := by
        simp only [hidx, hL_eval, rawL, AffineMap.coe_sub, LinearMap.coe_toAffineMap,
          AffineMap.const_apply, Pi.sub_apply, LinearMap.comp_apply, projD,
          LinearMap.coe_mk, AddHom.coe_mk]
        linarith
      have hσ_ne_lt : σ hidx ≠ Ordering.lt := by
        have hopen := (mem_openCell_iff.mp hz₀open) hidx
        intro hlt
        simp only [hlt] at hopen
        linarith
      have hy_nonneg : 0 ≤ L hidx y := by
        have hya := hyclosed hidx
        cases hσ : σ hidx
        · exact (hσ_ne_lt hσ).elim
        · simp only [hσ] at hya; exact le_of_eq hya.symm
        · simp only [hσ] at hya; exact hya
      simp only [hidx, hL_eval, rawL, AffineMap.coe_sub, LinearMap.coe_toAffineMap,
        AffineMap.const_apply, Pi.sub_apply, LinearMap.comp_apply, projD,
        LinearMap.coe_mk, AddHom.coe_mk] at hy_nonneg
      show l j t (fun i : Fin D => y i.val) ≤ c j t
      linarith
    have hy_in_im : (fun i : Fin D => y i.val) ∈ ⋃ j', P j' := Set.mem_iUnion.mpr ⟨j, hyPj⟩
    rw [hPunion] at hy_in_im
    obtain ⟨x₁, hx₁, hx₁eq⟩ := hy_in_im
    refine ⟨x₁, hx₁, ?_⟩
    ext t
    by_cases ht : t < D
    · exact congr_fun hx₁eq ⟨t, ht⟩
    · push Not at ht
      rw [emb.slice_vanish m x₁ hx₁.2 t ht, hyvanish t ht]

lemma affineIndependent_mixed_slice {M : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    [DecidableEq E] {L : Fin M → E →ᵃ[ℝ] ℝ} {bdryFun : E →ᵃ[ℝ] ℝ}
    {τB : Finset E} {C : Finset (Fin M → Ordering)} {b : (Fin M → Ordering) → E}
    (hB_indep : AffineIndependent ℝ (fun v : τB => (v : E)))
    (hB_zero : ∀ v ∈ τB, bdryFun v = 0)
    (hC_chain : IsSignChain C)
    (hC_open : ∀ σ ∈ C, b σ ∈ openCell L σ)
    (hC_pos : ∀ σ ∈ C, bdryFun (b σ) ≠ 0)
    (hB_closed : ∀ σ ∈ C, ∀ v ∈ τB, v ∈ closedCell L σ) :
    AffineIndependent ℝ (fun v : (τB ∪ C.image b : Finset E) => (v : E)) := by
  classical
  have hdisj : Disjoint τB (C.image b) := by
    rw [Finset.disjoint_left]
    intro v hvB hvC
    obtain ⟨σ, hσC, rfl⟩ := Finset.mem_image.mp hvC
    exact hC_pos σ hσC (hB_zero _ hvB)
  have hb_inj : Set.InjOn b (C : Set (Fin M → Ordering)) := fun σ₁ h₁ σ₂ h₂ heq =>
    (hC_open σ₁ h₁).symm.trans (heq ▸ hC_open σ₂ h₂)
  rw [affineIndependent_iff_of_fintype]
  intro w hw0 hsum
  let wExt : E → ℝ := fun v => if hv : v ∈ τB ∪ C.image b then w ⟨v, hv⟩ else 0
  have hsum_w : ∑ v ∈ τB ∪ C.image b, wExt v = 0 := by
    rw [← Finset.sum_attach (τB ∪ C.image b) wExt]
    have hcongr : ∑ v ∈ (τB ∪ C.image b).attach, wExt v.1 = ∑ v : (τB ∪ C.image b : Finset E), w v :=
      Finset.sum_congr rfl fun v _ => dif_pos v.2
    rw [hcongr, hw0]
  have hsum_v : ∑ v ∈ τB ∪ C.image b, wExt v • v = 0 := by
    rw [← Finset.sum_attach (τB ∪ C.image b) (fun v => wExt v • v)]
    have hcongr : ∑ v ∈ (τB ∪ C.image b).attach, wExt v.1 • v.1 =
        ∑ v : (τB ∪ C.image b : Finset E), w v • (v : E) :=
      Finset.sum_congr rfl fun v _ => by dsimp only [wExt]; rw [dif_pos v.2]
    rw [hcongr]
    have hlin := Finset.weightedVSub_eq_linear_combination (Finset.univ : Finset (τB ∪ C.image b : Finset E))
      (p := fun v : (τB ∪ C.image b : Finset E) => (v : E)) hw0
    rw [← hlin]; exact hsum
  -- Prove by induction on S.card that wExt (b σ) = 0 for all σ ∈ S
  have hstrip : ∀ (k : ℕ) (S : Finset (Fin M → Ordering)), S.card = k →
      S ⊆ C →
      (∑ v ∈ τB ∪ S.image b, wExt v = 0) →
      (∑ v ∈ τB ∪ S.image b, wExt v • v = 0) →
      ∀ σ ∈ S, wExt (b σ) = 0 := by
    intro k
    induction k with
    | zero =>
      intro S hcard _ _ _ σ hσ
      rw [Finset.card_eq_zero.mp hcard] at hσ
      exact (Finset.notMem_empty σ hσ).elim
    | succ k ih =>
      intro S hcard hSC hsw hsv
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hSchain : IsSignChain S := fun a ha c hc => hC_chain a (hSC ha) c (hSC hc)
      obtain ⟨σm, hσmS, hmax⟩ := hSchain.exists_max hSne
      let S' := S.erase σm
      have hS'card : S'.card = k := by rw [Finset.card_erase_of_mem hσmS, hcard]; omega
      have hS'sub : S' ⊆ C := (Finset.erase_subset σm S).trans hSC
      have hdisjS : Disjoint τB (S.image b) := hdisj.mono_right (Finset.image_subset_image hSC)
      have hnot_in_rest : b σm ∉ τB ∪ S'.image b := by
        intro hmem
        rcases Finset.mem_union.mp hmem with hB | hS'
        · exact hC_pos σm (hSC hσmS) (hB_zero _ hB)
        · obtain ⟨τ, hτS', hbeq⟩ := Finset.mem_image.mp hS'
          exact Finset.ne_of_mem_erase hτS' (hb_inj (hS'sub hτS') (hSC hσmS) hbeq)
      have hunion_eq : τB ∪ S.image b = insert (b σm) (τB ∪ S'.image b) := by
        rw [← Finset.insert_erase hσmS, Finset.image_insert, Finset.union_insert]
      have hwσm : wExt (b σm) = 0 := by
        by_cases hS'ne : S'.Nonempty
        · have hS'chain : IsSignChain S' := fun a ha c hc => hC_chain a (hS'sub ha) c (hS'sub hc)
          obtain ⟨τm, hτmS', hmax'⟩ := hS'chain.exists_max hS'ne
          have hlt : SignLt τm σm :=
            ⟨hmax τm (Finset.mem_of_mem_erase hτmS'), Finset.ne_of_mem_erase hτmS'⟩
          have hex_a : ∃ a : Fin M, τm a = Ordering.eq ∧ σm a ≠ Ordering.eq := by
            by_contra hno
            push Not at hno
            apply hlt.2
            funext a
            rcases hlt.1 a with hτ | hτ
            · rw [hτ, hno a hτ]
            · exact hτ
          obtain ⟨a, haτ, haσ⟩ := hex_a
          have hzero_rest : ∀ v ∈ τB ∪ S'.image b, L a v = 0 := by
            intro v hv
            rcases Finset.mem_union.mp hv with hvB | hvS'
            · have hcl := hB_closed τm (hS'sub hτmS') v hvB a
              simp only [haτ] at hcl; exact hcl
            · obtain ⟨σ, hσS', rfl⟩ := Finset.mem_image.mp hvS'
              have hle := hmax' σ hσS'
              have hσa : σ a = Ordering.eq := by
                rcases hle a with h | h
                · exact h
                · rwa [haτ] at h
              have hop := (mem_openCell_iff.mp (hC_open σ (hS'sub hσS'))) a
              simp only [hσa] at hop; exact hop
          have hne_top : L a (b σm) ≠ 0 := by
            have hop := (mem_openCell_iff.mp (hC_open σm (hSC hσmS))) a
            cases hσa : σm a
            · simp only [hσa] at hop; exact ne_of_lt hop
            · exact (haσ hσa).elim
            · simp only [hσa] at hop; exact ne_of_gt hop
          have hLa0 : ∑ v ∈ τB ∪ S.image b, wExt v * L a v = 0 := by
            rw [← affine_sum_zero_apply (L a) (τB ∪ S.image b) wExt (fun v => v) hsw, hsv, map_zero]
          rw [hunion_eq, Finset.sum_insert hnot_in_rest] at hLa0
          have hrest0 : ∑ v ∈ τB ∪ S'.image b, wExt v * L a v = 0 :=
            Finset.sum_eq_zero fun v hv => by rw [hzero_rest v hv, mul_zero]
          rw [hrest0, add_zero] at hLa0
          exact (mul_eq_zero.mp hLa0).resolve_right hne_top
        · rw [Finset.not_nonempty_iff_eq_empty] at hS'ne
          have hS'img : S'.image b = ∅ := by rw [hS'ne, Finset.image_empty]
          have hbf0 : ∑ v ∈ τB ∪ S.image b, wExt v * bdryFun v = 0 := by
            rw [← affine_sum_zero_apply bdryFun (τB ∪ S.image b) wExt (fun v => v) hsw, hsv, map_zero]
          rw [hunion_eq, hS'img, Finset.union_empty, Finset.sum_insert (by
            rwa [hS'img, Finset.union_empty] at hnot_in_rest)] at hbf0
          have hrest0 : ∑ v ∈ τB, wExt v * bdryFun v = 0 :=
            Finset.sum_eq_zero fun v hv => by rw [hB_zero v hv, mul_zero]
          rw [hrest0, add_zero] at hbf0
          exact (mul_eq_zero.mp hbf0).resolve_right (hC_pos σm (hSC hσmS))
      have hsw' : ∑ v ∈ τB ∪ S'.image b, wExt v = 0 := by
        rw [hunion_eq, Finset.sum_insert hnot_in_rest, hwσm, zero_add] at hsw; exact hsw
      have hsv' : ∑ v ∈ τB ∪ S'.image b, wExt v • v = 0 := by
        rw [hunion_eq, Finset.sum_insert hnot_in_rest, hwσm, zero_smul, zero_add] at hsv; exact hsv
      intro σ hσS
      by_cases hσeq : σ = σm
      · rwa [hσeq]
      · exact ih S' hS'card hS'sub hsw' hsv' σ (Finset.mem_erase.mpr ⟨hσeq, hσS⟩)
  have hCzero : ∀ σ ∈ C, wExt (b σ) = 0 :=
    hstrip C.card C rfl Finset.Subset.rfl hsum_w hsum_v
  have hBzero : ∀ v ∈ τB, wExt v = 0 := by
    rw [Finset.sum_union hdisj] at hsum_w hsum_v
    have hCw0 : ∑ v ∈ C.image b, wExt v = 0 :=
      Finset.sum_eq_zero fun v hv => by
        obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hv; exact hCzero σ hσ
    have hCv0 : ∑ v ∈ C.image b, wExt v • v = 0 :=
      Finset.sum_eq_zero fun v hv => by
        obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hv; rw [hCzero σ hσ, zero_smul]
    rw [hCw0, add_zero] at hsum_w
    rw [hCv0, add_zero] at hsum_v
    rw [affineIndependent_iff_of_fintype] at hB_indep
    have hBw : ∑ v : τB, wExt v.1 = 0 := by
      rw [← Finset.sum_attach τB wExt] at hsum_w; exact hsum_w
    have hBv : (Finset.univ.weightedVSub fun v : τB => (v : E)) (fun v : τB => wExt v.1) = 0 := by
      rw [Finset.weightedVSub_eq_linear_combination (Finset.univ : Finset τB) hBw]
      rw [← Finset.sum_attach τB (fun v => wExt v • v)] at hsum_v; exact hsum_v
    have hres := hB_indep (fun v : τB => wExt v.1) hBw hBv
    intro v hv
    exact hres ⟨v, hv⟩
  intro ⟨v, hv⟩
  have hv0 : wExt v = 0 := by
    rcases Finset.mem_union.mp hv with hvB | hvC
    · exact hBzero v hvB
    · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hvC; exact hCzero σ hσ
  dsimp only [wExt] at hv0
  rwa [dif_pos hv] at hv0

/-- A global locally finite straight triangulation of `Set.range emb.Φ` in `ℕ →₀ ℝ`. -/
structure GlobalTriangulation {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℝ) X] (emb : ProperPLEmbedding n X) where
  K : Geometry.SimplicialComplex ℝ (ℕ →₀ ℝ)
  space_eq : K.space = Set.range emb.Φ
  sliceFaces : ℕ → Finset (Finset (ℕ →₀ ℝ))
  faces_eq : K.faces = ⋃ m : ℕ, (sliceFaces m : Set (Finset (ℕ →₀ ℝ)))
  slice_bounds : ∀ (m : ℕ), ∀ τ ∈ sliceFaces m, ∀ v ∈ τ, (m : ℝ) ≤ v 0 ∧ v 0 ≤ (m : ℝ) + 1

lemma exists_globalTriangulation {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℝ) X] (emb : ProperPLEmbedding n X) :
    Nonempty (GlobalTriangulation emb) := by
  classical
  let S : ℕ → Set (ℕ →₀ ℝ) := fun m =>
    emb.Φ '' {x : X | (m : ℝ) ≤ emb.Φ x 0 ∧ emb.Φ x 0 ≤ (m : ℝ) + 1}
  let B : ℕ → Set (ℕ →₀ ℝ) := fun m =>
    emb.Φ '' {x : X | emb.Φ x 0 = (m : ℝ)}
  let VS : ℕ → Set (ℕ →₀ ℝ) := fun m => {z : ℕ →₀ ℝ | ∀ t, emb.sliceDim m ≤ t → z t = 0}
  let VB : ℕ → Set (ℕ →₀ ℝ) := fun m =>
    match m with
    | 0 => VS 0 ∩ {z | z 0 = 0}
    | k + 1 => VS k ∩ {z | z 0 = (k + 1 : ℝ)}
  -- Obtain slice functionals for every m : ℕ
  choose MS LS BS hLS_lo hLS_hi hLS_sep hLS_bdd hLS_cell using
    fun m => exists_slice_functionals emb m
  -- Boundary functionals LB m : Fin (MB m) → (ℕ →₀ ℝ) →ᵃ[ℝ] ℝ
  let MB : ℕ → ℕ := fun m =>
    match m with
    | 0 => MS 0
    | k + 1 => MS k + MS (k + 1)
  let LB : ∀ m : ℕ, Fin (MB m) → (ℕ →₀ ℝ) →ᵃ[ℝ] ℝ := fun m =>
    match m with
    | 0 => LS 0
    | k + 1 => Fin.addCases (LS k) (LS (k + 1))
  -- Helper lemmas on LB
  have hB_sub_VB : ∀ m, B m ⊆ VB m := by
    intro m
    cases m with
    | zero =>
      rintro z ⟨x, hx, rfl⟩
      have hx0 : emb.Φ x 0 = 0 := by simpa using hx
      exact ⟨emb.slice_vanish 0 x (by linarith), hx0⟩
    | succ k =>
      rintro z ⟨x, hx, rfl⟩
      have hxk : emb.Φ x 0 = (k : ℝ) + 1 := by simpa using hx
      exact ⟨emb.slice_vanish k x (by linarith), hxk⟩
  have hVB_aff : ∀ m, ∀ p ∈ VB m, ∀ y ∈ VB m, ∀ t : ℝ, p + t • (y - p) ∈ VB m := by
    intro m p hp y hy t
    cases m with
    | zero =>
      have hp0 : p 0 = 0 := hp.2
      have hy0 : y 0 = 0 := hy.2
      refine ⟨fun s hs => ?_, ?_⟩
      · simp [hp.1 s hs, hy.1 s hs]
      · show (p + t • (y - p)) 0 = 0; simp [hp0, hy0]
    | succ k =>
      have hp0 : p 0 = (k : ℝ) + 1 := hp.2
      have hy0 : y 0 = (k : ℝ) + 1 := hy.2
      refine ⟨fun s hs => ?_, ?_⟩
      · simp [hp.1 s hs, hy.1 s hs]
      · show (p + t • (y - p)) 0 = (k : ℝ) + 1; simp [hp0, hy0]
  have hLB_sep : ∀ m, ∀ x ∈ VB m, ∀ y ∈ VB m, (∀ a, LB m a x = LB m a y) → x = y := by
    intro m x hx y hy heq
    cases m with
    | zero => exact hLS_sep 0 x y hx.1 hy.1 heq
    | succ k =>
      refine hLS_sep k x y hx.1 hy.1 fun a => ?_
      have := heq (Fin.castAdd (MS (k + 1)) a)
      simpa only [LB, Fin.addCases_left] using this
  have hLB_bdd : ∀ m, ∃ Bb : ℝ, ∀ z ∈ B m, ∀ a, |LB m a z| ≤ Bb := by
    intro m
    cases m with
    | zero =>
      refine ⟨BS 0, fun z hz a => hLS_bdd 0 z ?_ a⟩
      obtain ⟨x, hx, rfl⟩ := hz
      have hx0 : emb.Φ x 0 = 0 := by simpa using hx
      exact ⟨x, ⟨by simp [hx0], by simp [hx0]⟩, rfl⟩
    | succ k =>
      refine ⟨max (BS k) (BS (k + 1)), fun z hz a => ?_⟩
      obtain ⟨x, hx, rfl⟩ := hz
      have hxk : (k : ℝ) ≤ emb.Φ x 0 ∧ emb.Φ x 0 ≤ (k : ℝ) + 1 := by
        have hx' : emb.Φ x 0 = (k : ℝ) + 1 := by simpa using hx
        constructor <;> linarith
      have hxk1 : ((k + 1 : ℕ) : ℝ) ≤ emb.Φ x 0 ∧ emb.Φ x 0 ≤ ((k + 1 : ℕ) : ℝ) + 1 := by
        have hx' : emb.Φ x 0 = ((k + 1 : ℕ) : ℝ) := hx
        constructor <;> linarith
      refine Fin.addCases (fun i => ?_) (fun i => ?_) a
      · simpa only [LB, Fin.addCases_left] using
          (hLS_bdd k _ ⟨x, hxk, rfl⟩ i).trans (le_max_left _ _)
      · simpa only [LB, Fin.addCases_right] using
          (hLS_bdd (k + 1) _ ⟨x, hxk1, rfl⟩ i).trans (le_max_right _ _)
  have hLB_cell : ∀ m, ∀ η, (openCell (LB m) η ∩ B m).Nonempty →
      closedCell (LB m) η ∩ VB m ⊆ B m := by
    rintro m η ⟨_, hz₀open, x₀, hx₀, rfl⟩ y ⟨hyc, hyV⟩
    cases m with
    | zero =>
      have hx0' : emb.Φ x₀ 0 = 0 := by simpa using hx₀
      have hx0S : emb.Φ x₀ ∈ S 0 := ⟨x₀, ⟨by simp [hx0'], by simp [hx0']⟩, rfl⟩
      have hyS : y ∈ S 0 := hLS_cell 0 η ⟨emb.Φ x₀, hz₀open, hx0S⟩ ⟨hyc, hyV.1⟩
      obtain ⟨x₁, _, rfl⟩ := hyS
      exact ⟨x₁, by simpa using hyV.2, rfl⟩
    | succ k =>
      let σk : Fin (MS k) → Ordering := fun i => η (Fin.castAdd (MS (k + 1)) i)
      have hz0_open_k : emb.Φ x₀ ∈ openCell (LS k) σk := by
        rw [mem_openCell_iff] at hz₀open ⊢
        intro i
        have := hz₀open (Fin.castAdd (MS (k + 1)) i)
        simpa only [LB, Fin.addCases_left, σk] using this
      have hyc_k : y ∈ closedCell (LS k) σk := by
        intro i
        have := hyc (Fin.castAdd (MS (k + 1)) i)
        simpa only [LB, Fin.addCases_left, σk] using this
      have hx0' : emb.Φ x₀ 0 = (k : ℝ) + 1 := by simpa using hx₀
      have hx0S : emb.Φ x₀ ∈ S k := ⟨x₀, ⟨by linarith, by linarith⟩, rfl⟩
      have hyS : y ∈ S k := hLS_cell k σk ⟨emb.Φ x₀, hz0_open_k, hx0S⟩ ⟨hyc_k, hyV.1⟩
      obtain ⟨x₁, _, rfl⟩ := hyS
      exact ⟨x₁, by simpa using hyV.2, rfl⟩
  -- Restriction of closedCell (LB m) to LS m (and to LS k when m = k + 1)
  have hLB_le_LS_right : ∀ (m : ℕ) {z y : ℕ →₀ ℝ},
      y ∈ closedCell (LB m) (signVec (LB m) z) → y ∈ closedCell (LS m) (signVec (LS m) z) := by
    intro m z y hy a
    cases m with
    | zero => exact hy a
    | succ k =>
      have h1 := hy (Fin.natAdd (MS k) a)
      simpa only [LB, signVec, Fin.addCases_right] using h1
  have hLB_le_LS_left : ∀ (k : ℕ) {z y : ℕ →₀ ℝ},
      y ∈ closedCell (LB (k + 1)) (signVec (LB (k + 1)) z) →
      y ∈ closedCell (LS k) (signVec (LS k) z) := by
    intro k z y hy a
    have h1 := hy (Fin.castAdd (MS (k + 1)) a)
    simpa only [LB, signVec, Fin.addCases_left] using h1
  -- Boundary vertices bB m η and boundary simplices TB m
  let validB : ∀ m : ℕ, Finset (Fin (MB m) → Ordering) := fun m =>
    Finset.univ.filter fun η => (openCell (LB m) η ∩ B m).Nonempty
  let bB : ∀ m : ℕ, (Fin (MB m) → Ordering) → (ℕ →₀ ℝ) := fun m η =>
    if h : (openCell (LB m) η ∩ B m).Nonempty then h.choose else 0
  have hbB_spec : ∀ m η, (openCell (LB m) η ∩ B m).Nonempty → bB m η ∈ openCell (LB m) η ∩ B m := by
    intro m η h; simp only [bB, dif_pos h]; exact h.choose_spec
  let chainsB : ∀ m : ℕ, Finset (Finset (Fin (MB m) → Ordering)) := fun m =>
    (validB m).powerset.filter fun C => C.Nonempty ∧ IsSignChain C
  let TB : ℕ → Finset (Finset (ℕ →₀ ℝ)) := fun m =>
    (chainsB m).image fun C => C.image (bB m)
  have hTB_mem_iff : ∀ m τ, τ ∈ TB m ↔ ∃ C : Finset (Fin (MB m) → Ordering),
      C.Nonempty ∧ IsSignChain C ∧ (∀ η ∈ C, (openCell (LB m) η ∩ B m).Nonempty) ∧
      τ = C.image (bB m) := by
    intro m τ
    simp only [TB, chainsB, validB, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset,
      Finset.subset_iff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨C, ⟨hCsub, hCne, hCch⟩, rfl⟩
      exact ⟨C, hCne, hCch, hCsub, rfl⟩
    · rintro ⟨C, hCne, hCch, hCval, rfl⟩
      exact ⟨C, ⟨hCval, hCne, hCch⟩, rfl⟩
  have hTB_zero : ∀ m, ∀ τ ∈ TB m, ∀ v ∈ τ, v 0 = (m : ℝ) := by
    intro m τ hτ v hv
    obtain ⟨C, _, _, hCval, rfl⟩ := (hTB_mem_iff m τ).mp hτ
    obtain ⟨η, hηC, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨x, hx, hxeq⟩ := (hbB_spec m η (hCval η hηC)).2
    rw [← hxeq]; exact hx
  have hTB_sub_B : ∀ m, ∀ τ ∈ TB m, convexHull ℝ (τ : Set (ℕ →₀ ℝ)) ⊆ B m := by
    intro m τ hτ
    obtain ⟨C, hCne, hCch, hCval, rfl⟩ := (hTB_mem_iff m τ).mp hτ
    obtain ⟨ηm, hηmC, hmax⟩ := hCch.exists_max hCne
    have hV_conv : Convex ℝ (VB m) := fun p hp y hy a b _ _ hab => by
      have hEq : a • p + b • y = p + b • (y - p) := by
        have ha : a = 1 - b := by linarith
        rw [ha]; module
      rw [hEq]; exact hVB_aff m p hp y hy b
    have hcell_conv : Convex ℝ (closedCell (LB m) ηm ∩ VB m) :=
      (closedCell_convex (LB m) ηm).inter hV_conv
    refine (convexHull_min ?_ hcell_conv).trans (hLB_cell m ηm (hCval ηm hηmC))
    intro v hv
    obtain ⟨η, hηC, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    have hsp := hbB_spec m η (hCval η hηC)
    exact ⟨closedCell_mono (hmax η hηC) (mem_closedCell_of_mem_openCell hsp.1), hB_sub_VB m hsp.2⟩
  -- Interior vertices bS m σ for slice m
  let validI : ∀ m : ℕ, Finset (Fin (MS m) → Ordering) := fun m =>
    Finset.univ.filter fun σ =>
      ∃ z ∈ openCell (LS m) σ ∩ S m, (m : ℝ) < z 0 ∧ z 0 < (m : ℝ) + 1
  let bS : ∀ m : ℕ, (Fin (MS m) → Ordering) → (ℕ →₀ ℝ) := fun m σ =>
    if h : ∃ z ∈ openCell (LS m) σ ∩ S m, (m : ℝ) < z 0 ∧ z 0 < (m : ℝ) + 1 then h.choose else 0
  have hbS_spec : ∀ m σ, σ ∈ validI m →
      bS m σ ∈ openCell (LS m) σ ∩ S m ∧ (m : ℝ) < bS m σ 0 ∧ bS m σ 0 < (m : ℝ) + 1 := by
    intro m σ hσ
    have hex : ∃ z ∈ openCell (LS m) σ ∩ S m, (m : ℝ) < z 0 ∧ z 0 < (m : ℝ) + 1 :=
      (Finset.mem_filter.mp hσ).2
    simp only [bS, dif_pos hex]
    exact hex.choose_spec
  let chainsI : ∀ m : ℕ, Finset (Finset (Fin (MS m) → Ordering)) := fun m =>
    (validI m).powerset.filter fun C => C.Nonempty ∧ IsSignChain C
  -- Slice faces (5-case finite union)
  let sliceFaces : ℕ → Finset (Finset (ℕ →₀ ℝ)) := fun m =>
    TB m ∪ TB (m + 1) ∪
    ((chainsI m).image fun C => C.image (bS m)) ∪
    (((TB m ×ˢ chainsI m).filter fun p => ∀ σ ∈ p.2, ∀ v ∈ p.1, v ∈ closedCell (LS m) σ).image
      fun p => p.1 ∪ p.2.image (bS m)) ∪
    (((TB (m + 1) ×ˢ chainsI m).filter fun p => ∀ σ ∈ p.2, ∀ v ∈ p.1, v ∈ closedCell (LS m) σ).image
      fun p => p.1 ∪ p.2.image (bS m))
  -- Slice bounds
  have hslice_bounds : ∀ (m : ℕ), ∀ τ ∈ sliceFaces m, ∀ v ∈ τ, (m : ℝ) ≤ v 0 ∧ v 0 ≤ (m : ℝ) + 1 := by
    intro m τ hτ v hv
    have hb_in : ∀ u ∈ τ, (m : ℝ) ≤ u 0 ∧ u 0 ≤ (m : ℝ) + 1 → (m : ℝ) ≤ u 0 ∧ u 0 ≤ (m : ℝ) + 1 :=
      fun _ _ h => h
    simp only [sliceFaces, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product] at hτ
    rcases hτ with (((h1 | h2) | ⟨C, hC, rfl⟩) | ⟨⟨τB, C⟩, ⟨⟨hτB, hC⟩, _⟩, rfl⟩) |
      ⟨⟨τB, C⟩, ⟨⟨hτB, hC⟩, _⟩, rfl⟩
    · have := hTB_zero m τ h1 v hv; constructor <;> linarith
    · have := hTB_zero (m + 1) τ h2 v hv; push_cast at this; constructor <;> linarith
    · obtain ⟨σ, hσC, rfl⟩ := Finset.mem_image.mp hv
      have hsp := hbS_spec m σ ((Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1) hσC)
      exact ⟨hsp.2.1.le, hsp.2.2.le⟩
    · rcases Finset.mem_union.mp hv with hvB | hvI
      · have := hTB_zero m τB hτB v hvB; constructor <;> linarith
      · obtain ⟨σ, hσC, rfl⟩ := Finset.mem_image.mp hvI
        have hsp := hbS_spec m σ ((Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1) hσC)
        exact ⟨hsp.2.1.le, hsp.2.2.le⟩
    · rcases Finset.mem_union.mp hv with hvB | hvI
      · have := hTB_zero (m + 1) τB hτB v hvB; push_cast at this; constructor <;> linarith
      · obtain ⟨σ, hσC, rfl⟩ := Finset.mem_image.mp hvI
        have hsp := hbS_spec m σ ((Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1) hσC)
        exact ⟨hsp.2.1.le, hsp.2.2.le⟩
  -- Nonempty & downward closure of TB and sliceFaces
  have hTB_down : ∀ m {τ τ' : Finset (ℕ →₀ ℝ)}, τ ∈ TB m → τ' ⊆ τ → τ'.Nonempty → τ' ∈ TB m := by
    intro m τ τ' hτ hsub hne
    obtain ⟨C, _, hCch, hCval, rfl⟩ := (hTB_mem_iff m τ).mp hτ
    let C' := C.filter fun η => bB m η ∈ τ'
    have hC'sub : C' ⊆ C := Finset.filter_subset _ C
    have hImg : C'.image (bB m) = τ' := by
      ext v
      simp only [C', Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨η, ⟨_, hv⟩, rfl⟩; exact hv
      · intro hv
        obtain ⟨η, hηC, rfl⟩ := Finset.mem_image.mp (hsub hv)
        exact ⟨η, ⟨hηC, hv⟩, rfl⟩
    have hC'ne : C'.Nonempty := by
      obtain ⟨v, hv⟩ := hne
      rw [← hImg] at hv
      obtain ⟨η, hη, _⟩ := Finset.mem_image.mp hv
      exact ⟨η, hη⟩
    exact (hTB_mem_iff m τ').mpr ⟨C', hC'ne, fun a ha c hc => hCch a (hC'sub ha) c (hC'sub hc),
      fun η hη => hCval η (hC'sub hη), hImg.symm⟩
  have hslice_ne : ∀ m, ∀ τ ∈ sliceFaces m, τ.Nonempty := by
    intro m τ hτ
    simp only [sliceFaces, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product] at hτ
    rcases hτ with (((h1 | h2) | ⟨C, hC, rfl⟩) | ⟨⟨τB, C⟩, ⟨⟨_, hC⟩, _⟩, rfl⟩) |
      ⟨⟨τB, C⟩, ⟨⟨_, hC⟩, _⟩, rfl⟩
    · obtain ⟨C, hCne, _, _, rfl⟩ := (hTB_mem_iff m τ).mp h1; exact hCne.image _
    · obtain ⟨C, hCne, _, _, rfl⟩ := (hTB_mem_iff (m + 1) τ).mp h2; exact hCne.image _
    · exact (Finset.mem_filter.mp hC).2.1.image _
    · exact ((Finset.mem_filter.mp hC).2.1.image _).mono Finset.subset_union_right
    · exact ((Finset.mem_filter.mp hC).2.1.image _).mono Finset.subset_union_right
  have hslice_down : ∀ m {τ τ' : Finset (ℕ →₀ ℝ)}, τ ∈ sliceFaces m → τ' ⊆ τ → τ'.Nonempty →
      τ' ∈ sliceFaces m := by
    intro m τ τ' hτ hsub hne
    have hsub_chainI : ∀ {C : Finset (Fin (MS m) → Ordering)} {τI : Finset (ℕ →₀ ℝ)},
        C ∈ chainsI m → τI ⊆ C.image (bS m) → τI.Nonempty →
        ∃ C' ∈ chainsI m, C' ⊆ C ∧ τI = C'.image (bS m) := by
      intro C τI hC hsubI hneI
      let C' := C.filter fun σ => bS m σ ∈ τI
      have hC'sub : C' ⊆ C := Finset.filter_subset _ C
      have hImg : C'.image (bS m) = τI := by
        ext v
        simp only [C', Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨σ, ⟨_, hv⟩, rfl⟩; exact hv
        · intro hv
          obtain ⟨σ, hσC, rfl⟩ := Finset.mem_image.mp (hsubI hv)
          exact ⟨σ, ⟨hσC, hv⟩, rfl⟩
      have hC'ne : C'.Nonempty := by
        obtain ⟨v, hv⟩ := hneI
        rw [← hImg] at hv
        obtain ⟨σ, hσ, _⟩ := Finset.mem_image.mp hv
        exact ⟨σ, hσ⟩
      have hC'in : C' ∈ chainsI m := by
        simp only [chainsI, Finset.mem_filter, Finset.mem_powerset] at hC ⊢
        exact ⟨hC'sub.trans hC.1, hC'ne, fun a ha c hc => hC.2.2 a (hC'sub ha) c (hC'sub hc)⟩
      exact ⟨C', hC'in, hC'sub, hImg.symm⟩
    simp only [sliceFaces, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product] at hτ ⊢
    rcases hτ with (((h1 | h2) | ⟨C, hC, rfl⟩) | ⟨⟨τB, C⟩, ⟨⟨hτB, hC⟩, hcl⟩, rfl⟩) |
      ⟨⟨τB, C⟩, ⟨⟨hτB, hC⟩, hcl⟩, rfl⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl (hTB_down m h1 hsub hne))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (hTB_down (m + 1) h2 hsub hne))))
    · obtain ⟨C', hC', _, rfl⟩ := hsub_chainI hC hsub hne
      exact Or.inl (Or.inl (Or.inr ⟨C', hC', rfl⟩))
    · let τB' := τ' ∩ τB
      let τI' := τ' ∩ C.image (bS m)
      have hsplit : τ' = τB' ∪ τI' := by
        ext v; simp only [τB', τI', Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hv; rcases Finset.mem_union.mp (hsub hv) with hB | hI
          · exact Or.inl ⟨hv, hB⟩
          · exact Or.inr ⟨hv, hI⟩
        · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
      by_cases hBne : τB'.Nonempty
      · by_cases hIne : τI'.Nonempty
        · obtain ⟨C', hC', hC'sub, hIeq⟩ := hsub_chainI hC Finset.inter_subset_right hIne
          refine Or.inl (Or.inr ⟨(τB', C'), ⟨⟨hTB_down m hτB Finset.inter_subset_right hBne, hC'⟩,
            fun σ hσ v hv => hcl σ (hC'sub hσ) v (Finset.inter_subset_right hv)⟩, ?_⟩)
          rw [← hIeq, ← hsplit]
        · rw [Finset.not_nonempty_iff_eq_empty] at hIne
          rw [hIne, Finset.union_empty] at hsplit
          exact Or.inl (Or.inl (Or.inl (Or.inl (hTB_down m hτB (hsplit ▸ Finset.inter_subset_right) hne))))
      · rw [Finset.not_nonempty_iff_eq_empty] at hBne
        rw [hBne, Finset.empty_union] at hsplit
        obtain ⟨C', hC', _, hIeq⟩ := hsub_chainI hC (hsplit ▸ Finset.inter_subset_right) hne
        exact Or.inl (Or.inl (Or.inr ⟨C', hC', hIeq.symm⟩))
    · let τB' := τ' ∩ τB
      let τI' := τ' ∩ C.image (bS m)
      have hsplit : τ' = τB' ∪ τI' := by
        ext v; simp only [τB', τI', Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hv; rcases Finset.mem_union.mp (hsub hv) with hB | hI
          · exact Or.inl ⟨hv, hB⟩
          · exact Or.inr ⟨hv, hI⟩
        · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
      by_cases hBne : τB'.Nonempty
      · by_cases hIne : τI'.Nonempty
        · obtain ⟨C', hC', hC'sub, hIeq⟩ := hsub_chainI hC Finset.inter_subset_right hIne
          refine Or.inr ⟨(τB', C'), ⟨⟨hTB_down (m + 1) hτB Finset.inter_subset_right hBne, hC'⟩,
            fun σ hσ v hv => hcl σ (hC'sub hσ) v (Finset.inter_subset_right hv)⟩, ?_⟩
          rw [← hIeq, ← hsplit]
        · rw [Finset.not_nonempty_iff_eq_empty] at hIne
          rw [hIne, Finset.union_empty] at hsplit
          exact Or.inl (Or.inl (Or.inl (Or.inr (hTB_down (m + 1) hτB (hsplit ▸ Finset.inter_subset_right) hne))))
      · rw [Finset.not_nonempty_iff_eq_empty] at hBne
        rw [hBne, Finset.empty_union] at hsplit
        obtain ⟨C', hC', _, hIeq⟩ := hsub_chainI hC (hsplit ▸ Finset.inter_subset_right) hne
        exact Or.inl (Or.inl (Or.inr ⟨C', hC', hIeq.symm⟩))
  -- Affine independence of every τ ∈ sliceFaces m
  have hTB_indep : ∀ m, ∀ τ ∈ TB m, AffineIndependent ℝ (fun v : τ => (v : ℕ →₀ ℝ)) := by
    intro m τ hτ
    obtain ⟨C, _, hCch, hCval, rfl⟩ := (hTB_mem_iff m τ).mp hτ
    exact affineIndependent_of_signChain hCch fun η hη => (hbB_spec m η (hCval η hη)).1
  have hslice_indep : ∀ m, ∀ τ ∈ sliceFaces m, AffineIndependent ℝ (fun v : τ => (v : ℕ →₀ ℝ)) := by
    intro m τ hτ
    simp only [sliceFaces, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product] at hτ
    rcases hτ with (((h1 | h2) | ⟨C, hC, rfl⟩) | ⟨⟨τB, C⟩, ⟨⟨hτB, hC⟩, hcl⟩, rfl⟩) |
      ⟨⟨τB, C⟩, ⟨⟨hτB, hC⟩, hcl⟩, rfl⟩
    · exact hTB_indep m τ h1
    · exact hTB_indep (m + 1) τ h2
    · exact affineIndependent_of_signChain (Finset.mem_filter.mp hC).2.2 fun σ hσ =>
        (hbS_spec m σ ((Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1) hσ)).1.1
    · obtain ⟨a_lo, ha_lo⟩ := hLS_lo m
      refine affineIndependent_mixed_slice (L := LS m) (bdryFun := LS m a_lo)
        (hTB_indep m τB hτB)
        (fun v hv => by rw [ha_lo, hTB_zero m τB hτB v hv, sub_self])
        (Finset.mem_filter.mp hC).2.2
        (fun σ hσ => (hbS_spec m σ ((Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1) hσ)).1.1)
        (fun σ hσ => by
          rw [ha_lo]
          have := (hbS_spec m σ ((Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1) hσ)).2.1
          linarith)
        hcl
    · obtain ⟨a_hi, ha_hi⟩ := hLS_hi m
      refine affineIndependent_mixed_slice (L := LS m) (bdryFun := LS m a_hi)
        (hTB_indep (m + 1) τB hτB)
        (fun v hv => by
          rw [ha_hi, hTB_zero (m + 1) τB hτB v hv]
          push_cast; ring)
        (Finset.mem_filter.mp hC).2.2
        (fun σ hσ => (hbS_spec m σ ((Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1) hσ)).1.1)
        (fun σ hσ => by
          rw [ha_hi]
          have := (hbS_spec m σ ((Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1) hσ)).2.2
          linarith)
        hcl
  -- Covering: each convexHull is in Set.range emb.Φ, and every emb.Φ x is covered
  have hslice_sub_range : ∀ m, ∀ τ ∈ sliceFaces m, convexHull ℝ (τ : Set (ℕ →₀ ℝ)) ⊆ S m := by
    intro m τ hτ
    have hBm_sub : B m ⊆ S m := by
      rintro z ⟨x, hx, rfl⟩
      have hx' : emb.Φ x 0 = (m : ℝ) := hx
      exact ⟨x, ⟨by linarith, by linarith⟩, rfl⟩
    have hBm1_sub : B (m + 1) ⊆ S m := by
      rintro z ⟨x, hx, rfl⟩
      have hx' : emb.Φ x 0 = (m : ℝ) + 1 := by simpa using hx
      exact ⟨x, ⟨by linarith, by linarith⟩, rfl⟩
    have hVS_conv : Convex ℝ (VS m) := fun p hp y hy a b _ _ _ t ht => by
      simp [hp t ht, hy t ht]
    have hS_sub_VS : S m ⊆ VS m := fun z ⟨x, hx, hxeq⟩ t ht => by
      rw [← hxeq]; exact emb.slice_vanish m x hx.2 t ht
    simp only [sliceFaces, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product] at hτ
    rcases hτ with (((h1 | h2) | ⟨C, hC, rfl⟩) | ⟨⟨τB, C⟩, ⟨⟨hτB, hC⟩, hcl⟩, rfl⟩) |
      ⟨⟨τB, C⟩, ⟨⟨hτB, hC⟩, hcl⟩, rfl⟩
    · exact (hTB_sub_B m τ h1).trans hBm_sub
    · exact (hTB_sub_B (m + 1) τ h2).trans hBm1_sub
    · obtain ⟨σm, hσmC, hmax⟩ := (Finset.mem_filter.mp hC).2.2.exists_max (Finset.mem_filter.mp hC).2.1
      have hsp := hbS_spec m σm ((Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1) hσmC)
      refine (convexHull_min ?_ ((closedCell_convex (LS m) σm).inter hVS_conv)).trans
        (hLS_cell m σm ⟨bS m σm, hsp.1⟩)
      intro v hv
      obtain ⟨σ, hσC, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      have hsp' := hbS_spec m σ ((Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1) hσC)
      exact ⟨closedCell_mono (hmax σ hσC) (mem_closedCell_of_mem_openCell hsp'.1.1), hS_sub_VS hsp'.1.2⟩
    · obtain ⟨σm, hσmC, hmax⟩ := (Finset.mem_filter.mp hC).2.2.exists_max (Finset.mem_filter.mp hC).2.1
      have hsp := hbS_spec m σm ((Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1) hσmC)
      refine (convexHull_min ?_ ((closedCell_convex (LS m) σm).inter hVS_conv)).trans
        (hLS_cell m σm ⟨bS m σm, hsp.1⟩)
      intro v hv
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hv) with hvB | hvI
      · refine ⟨hcl σm hσmC v hvB, hS_sub_VS (hBm_sub ?_)⟩
        exact hTB_sub_B m τB hτB (subset_convexHull ℝ _ (Finset.mem_coe.mpr hvB))
      · obtain ⟨σ, hσC, rfl⟩ := Finset.mem_image.mp hvI
        have hsp' := hbS_spec m σ ((Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1) hσC)
        exact ⟨closedCell_mono (hmax σ hσC) (mem_closedCell_of_mem_openCell hsp'.1.1), hS_sub_VS hsp'.1.2⟩
    · obtain ⟨σm, hσmC, hmax⟩ := (Finset.mem_filter.mp hC).2.2.exists_max (Finset.mem_filter.mp hC).2.1
      have hsp := hbS_spec m σm ((Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1) hσmC)
      refine (convexHull_min ?_ ((closedCell_convex (LS m) σm).inter hVS_conv)).trans
        (hLS_cell m σm ⟨bS m σm, hsp.1⟩)
      intro v hv
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hv) with hvB | hvI
      · refine ⟨hcl σm hσmC v hvB, hS_sub_VS (hBm1_sub ?_)⟩
        exact hTB_sub_B (m + 1) τB hτB (subset_convexHull ℝ _ (Finset.mem_coe.mpr hvB))
      · obtain ⟨σ, hσC, rfl⟩ := Finset.mem_image.mp hvI
        have hsp' := hbS_spec m σ ((Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1) hσC)
        exact ⟨closedCell_mono (hmax σ hσC) (mem_closedCell_of_mem_openCell hsp'.1.1), hS_sub_VS hsp'.1.2⟩
  -- Covering of S m by sliceFaces m
  have hslice_cov : ∀ (m : ℕ) (y : ℕ →₀ ℝ), y ∈ S m →
      ∃ τ ∈ sliceFaces m, y ∈ convexHull ℝ (τ : Set (ℕ →₀ ℝ)) := by
    intro m y hySm
    have hy_bounds : (m : ℝ) ≤ y 0 ∧ y 0 ≤ (m : ℝ) + 1 := by
      obtain ⟨x, hx, rfl⟩ := hySm; exact hx
    have hcov_B : ∀ (k : ℕ) (z : ℕ →₀ ℝ), z ∈ B k →
        ∃ τB ∈ TB k, (∀ v ∈ τB, v ∈ closedCell (LB k) (signVec (LB k) z)) ∧
          z ∈ convexHull ℝ (τB : Set (ℕ →₀ ℝ)) := by
      intro k z hz
      obtain ⟨C, hCne, hCch, hCval, hCle, hzhull⟩ :=
        barycentric_sign_covering (hB_sub_VB k) (hVB_aff k) (hLB_sep k) (hLB_bdd k) (hLB_cell k)
          (bB k) (hbB_spec k) z hz
      refine ⟨C.image (bB k), (hTB_mem_iff k _).mpr ⟨C, hCne, hCch, hCval, rfl⟩, ?_, hzhull⟩
      intro v hv
      obtain ⟨η, hηC, rfl⟩ := Finset.mem_image.mp hv
      exact closedCell_mono (hCle η hηC) (mem_closedCell_of_mem_openCell (hbB_spec k η (hCval η hηC)).1)
    have hcov_int : ∀ (k : ℕ) (z : ℕ →₀ ℝ), z ∈ S m → (m : ℝ) < z 0 → z 0 < (m : ℝ) + 1 →
        signCard (signVec (LS m) z) ≤ k →
        ∃ (C : Finset (Fin (MS m) → Ordering)) (optB : Option (Finset (ℕ →₀ ℝ))),
          C ∈ chainsI m ∧
          (∀ σ ∈ C, SignLe σ (signVec (LS m) z)) ∧
          (match optB with
            | none => z ∈ convexHull ℝ ((C.image (bS m) : Finset (ℕ →₀ ℝ)) : Set (ℕ →₀ ℝ))
            | some τB => (τB ∈ TB m ∨ τB ∈ TB (m + 1)) ∧
                (∀ σ ∈ C, ∀ v ∈ τB, v ∈ closedCell (LS m) σ) ∧
                z ∈ convexHull ℝ (((τB ∪ C.image (bS m) : Finset (ℕ →₀ ℝ)) : Set (ℕ →₀ ℝ)))) := by
      intro k
      induction k with
      | zero =>
        intro z hzSm hzm hzm1 hcard
        set σ := signVec (LS m) z
        have hσval : σ ∈ validI m := Finset.mem_filter.mpr ⟨Finset.mem_univ σ, z, ⟨rfl, hzSm⟩, hzm, hzm1⟩
        have hsp := hbS_spec m σ hσval
        have hz_eq : z = bS m σ := by
          refine hLS_sep m z (bS m σ)
            (by obtain ⟨x, hx, rfl⟩ := hzSm; exact emb.slice_vanish m x hx.2)
            (by obtain ⟨x, hx, hxeq⟩ := hsp.1.2; rw [← hxeq]; exact emb.slice_vanish m x hx.2)
            fun a => ?_
          have hσa : σ a = Ordering.eq := by
            by_contra hne_eq
            have hpos : 0 < signCard σ := Finset.card_pos.mpr ⟨a, by simp [hne_eq]⟩
            omega
          have h1 := (mem_openCell_iff.mp (show z ∈ openCell (LS m) σ from rfl)) a
          have h2 := (mem_openCell_iff.mp hsp.1.1) a
          simp only [hσa] at h1 h2; rw [h1, h2]
        refine ⟨{σ}, none, ?_, fun τ hτ => by rw [Finset.mem_singleton.mp hτ]; exact signLe_refl _, ?_⟩
        · simp only [chainsI, Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff]
          exact ⟨hσval, Finset.singleton_nonempty σ, fun a ha c hc => by
            rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hc]; exact Or.inl (signLe_refl _)⟩
        · rw [hz_eq, Finset.image_singleton, Finset.coe_singleton]
          exact subset_convexHull ℝ _ (Set.mem_singleton _)
      | succ k ih =>
        intro z hzSm hzm hzm1 hcard
        set σ := signVec (LS m) z
        have hσval : σ ∈ validI m := Finset.mem_filter.mpr ⟨Finset.mem_univ σ, z, ⟨rfl, hzSm⟩, hzm, hzm1⟩
        have hsp := hbS_spec m σ hσval
        by_cases hzb : z = bS m σ
        · refine ⟨{σ}, none, ?_, fun τ hτ => by rw [Finset.mem_singleton.mp hτ]; exact signLe_refl _, ?_⟩
          · simp only [chainsI, Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff]
            exact ⟨hσval, Finset.singleton_nonempty σ, fun a ha c hc => by
              rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hc]; exact Or.inl (signLe_refl _)⟩
          · rw [hzb, Finset.image_singleton, Finset.coe_singleton]
            exact subset_convexHull ℝ _ (Set.mem_singleton _)
        · have hzVS : z ∈ VS m := by obtain ⟨x, hx, rfl⟩ := hzSm; exact emb.slice_vanish m x hx.2
          have hbVS : bS m σ ∈ VS m := by obtain ⟨x, hx, hxeq⟩ := hsp.1.2; rw [← hxeq]; exact emb.slice_vanish m x hx.2
          have hsep_z : ∃ a, LS m a z ≠ LS m a (bS m σ) := by
            by_contra hall; push Not at hall
            exact hzb (hLS_sep m z (bS m σ) hzVS hbVS hall)
          have hVS_aff : ∀ t : ℝ, bS m σ + t • (z - bS m σ) ∈ VS m := fun t s hs => by
            simp [hbVS s hs, hzVS s hs]
          have hbdd_cell : ∃ Bbd : ℝ, ∀ u ∈ closedCell (LS m) σ ∩ VS m, ∀ a, |LS m a u| ≤ Bbd :=
            ⟨BS m, fun u hu => hLS_bdd m u (hLS_cell m σ ⟨bS m σ, hsp.1⟩ hu)⟩
          have hblock := exists_blocking_of_bounded hsp.1.1 (mem_closedCell_of_mem_openCell rfl)
            hVS_aff hsep_z hbdd_cell
          obtain ⟨t, w, ht1, hw_def, hw_closed, hw_lt, hz_eq⟩ :=
            ray_exit_signVec hsp.1.1 (mem_closedCell_of_mem_openCell rfl) hblock
          have hwVS : w ∈ VS m := hw_def ▸ hVS_aff t
          have hwSm : w ∈ S m := hLS_cell m σ ⟨bS m σ, hsp.1⟩ ⟨hw_closed, hwVS⟩
          have hw_bounds : (m : ℝ) ≤ w 0 ∧ w 0 ≤ (m : ℝ) + 1 := by
            obtain ⟨x, hx, rfl⟩ := hwSm; exact hx
          have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
          have hinv_le : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1
          by_cases hwm : w 0 = (m : ℝ)
          · have hwBm : w ∈ B m := by obtain ⟨x, _, rfl⟩ := hwSm; exact ⟨x, hwm, rfl⟩
            obtain ⟨τB, hτB, hτBcl, hwhull⟩ := hcov_B m w hwBm
            refine ⟨{σ}, some τB, ?_, fun τ hτ => by rw [Finset.mem_singleton.mp hτ]; exact signLe_refl _,
              Or.inl hτB, ?_, ?_⟩
            · simp only [chainsI, Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff]
              exact ⟨hσval, Finset.singleton_nonempty σ, fun a ha c hc => by
                rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hc]; exact Or.inl (signLe_refl _)⟩
            · intro τ hτ v hv
              rw [Finset.mem_singleton.mp hτ]
              exact closedCell_mono hw_lt.1 (hLB_le_LS_right m (hτBcl v hv))
            · have hb_mem : bS m σ ∈ convexHull ℝ (((τB ∪ ({σ} : Finset _).image (bS m) : Finset _) : Set _)) :=
                subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_union_right _ (by simp)))
              have hw_mem : w ∈ convexHull ℝ (((τB ∪ ({σ} : Finset _).image (bS m) : Finset _) : Set _)) :=
                convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_left) hwhull
              rw [hz_eq]
              exact convex_convexHull ℝ _ hb_mem hw_mem (sub_nonneg.mpr hinv_le)
                (inv_nonneg.mpr htpos.le) (by ring)
          · by_cases hwm1 : w 0 = (m : ℝ) + 1
            · have hwBm1 : w ∈ B (m + 1) := by
                obtain ⟨x, _, rfl⟩ := hwSm; exact ⟨x, by push_cast; exact hwm1, rfl⟩
              obtain ⟨τB, hτB, hτBcl, hwhull⟩ := hcov_B (m + 1) w hwBm1
              refine ⟨{σ}, some τB, ?_, fun τ hτ => by rw [Finset.mem_singleton.mp hτ]; exact signLe_refl _,
                Or.inr hτB, ?_, ?_⟩
              · simp only [chainsI, Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff]
                exact ⟨hσval, Finset.singleton_nonempty σ, fun a ha c hc => by
                  rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hc]; exact Or.inl (signLe_refl _)⟩
              · intro τ hτ v hv
                rw [Finset.mem_singleton.mp hτ]
                exact closedCell_mono hw_lt.1 (hLB_le_LS_left m (hτBcl v hv))
              · have hb_mem : bS m σ ∈ convexHull ℝ (((τB ∪ ({σ} : Finset _).image (bS m) : Finset _) : Set _)) :=
                  subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_union_right _ (by simp)))
                have hw_mem : w ∈ convexHull ℝ (((τB ∪ ({σ} : Finset _).image (bS m) : Finset _) : Set _)) :=
                  convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_left) hwhull
                rw [hz_eq]
                exact convex_convexHull ℝ _ hb_mem hw_mem (sub_nonneg.mpr hinv_le)
                  (inv_nonneg.mpr htpos.le) (by ring)
            · have hw_gt : (m : ℝ) < w 0 := lt_of_le_of_ne hw_bounds.1 (Ne.symm hwm)
              have hw_lt1 : w 0 < (m : ℝ) + 1 := lt_of_le_of_ne hw_bounds.2 hwm1
              have hw_card : signCard (signVec (LS m) w) ≤ k := by
                have := signCard_lt_of_signLt hw_lt; omega
              obtain ⟨C', optB, hC'in, hC'le, hwhull⟩ := ih w hwSm hw_gt hw_lt1 hw_card
              have hC_ins : insert σ C' ∈ chainsI m := by
                simp only [chainsI, Finset.mem_filter, Finset.mem_powerset] at hC'in ⊢
                refine ⟨Finset.insert_subset hσval hC'in.1, Finset.insert_nonempty σ C', ?_⟩
                intro τ₁ h₁ τ₂ h₂
                rcases Finset.mem_insert.mp h₁ with rfl | h₁'
                · rcases Finset.mem_insert.mp h₂ with rfl | h₂'
                  · exact Or.inl (signLe_refl _)
                  · exact Or.inr (signLe_trans (hC'le τ₂ h₂') hw_lt.1)
                · rcases Finset.mem_insert.mp h₂ with rfl | h₂'
                  · exact Or.inl (signLe_trans (hC'le τ₁ h₁') hw_lt.1)
                  · exact hC'in.2.2 τ₁ h₁' τ₂ h₂'
              have hC_le : ∀ τ ∈ insert σ C', SignLe τ σ := fun τ hτ => by
                rcases Finset.mem_insert.mp hτ with rfl | hτ'
                · exact signLe_refl _
                · exact signLe_trans (hC'le τ hτ') hw_lt.1
              cases optB with
              | none =>
                refine ⟨insert σ C', none, hC_ins, hC_le, ?_⟩
                have hb_mem : bS m σ ∈ convexHull ℝ (((insert σ C').image (bS m) : Finset _) : Set _) :=
                  subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)))
                have hw_mem : w ∈ convexHull ℝ (((insert σ C').image (bS m) : Finset _) : Set _) :=
                  convexHull_mono (Finset.coe_subset.mpr (Finset.image_subset_image (Finset.subset_insert _ _))) hwhull
                rw [hz_eq]
                exact convex_convexHull ℝ _ hb_mem hw_mem (sub_nonneg.mpr hinv_le)
                  (inv_nonneg.mpr htpos.le) (by ring)
              | some τB =>
                obtain ⟨hτB_mem, hτB_cl, hwhull'⟩ := hwhull
                refine ⟨insert σ C', some τB, hC_ins, hC_le, hτB_mem, ?_, ?_⟩
                · intro τ hτ v hv
                  rcases Finset.mem_insert.mp hτ with rfl | hτ'
                  · obtain ⟨τ₀, hτ₀⟩ := (Finset.mem_filter.mp hC'in).2.1
                    exact closedCell_mono (signLe_trans (hC'le τ₀ hτ₀) hw_lt.1) (hτB_cl τ₀ hτ₀ v hv)
                  · exact hτB_cl τ hτ' v hv
                · have hb_mem : bS m σ ∈ convexHull ℝ (((τB ∪ (insert σ C').image (bS m) : Finset _) : Set _)) :=
                    subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_union_right _
                      (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _))))
                  have hw_mem : w ∈ convexHull ℝ (((τB ∪ (insert σ C').image (bS m) : Finset _) : Set _)) :=
                    convexHull_mono (Finset.coe_subset.mpr (Finset.union_subset_union_right
                      (Finset.image_subset_image (Finset.subset_insert _ _)))) hwhull'
                  rw [hz_eq]
                  exact convex_convexHull ℝ _ hb_mem hw_mem (sub_nonneg.mpr hinv_le)
                    (inv_nonneg.mpr htpos.le) (by ring)
    by_cases hym : y 0 = (m : ℝ)
    · have hyBm : y ∈ B m := by obtain ⟨x, _, rfl⟩ := hySm; exact ⟨x, hym, rfl⟩
      obtain ⟨τB, hτB, _, hyhull⟩ := hcov_B m y hyBm
      exact ⟨τB, by simp only [sliceFaces, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl hτB))), hyhull⟩
    · by_cases hym1 : y 0 = (m : ℝ) + 1
      · have hyBm1 : y ∈ B (m + 1) := by
          obtain ⟨x, _, rfl⟩ := hySm; exact ⟨x, by push_cast; exact hym1, rfl⟩
        obtain ⟨τB, hτB, _, hyhull⟩ := hcov_B (m + 1) y hyBm1
        exact ⟨τB, by simp only [sliceFaces, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inr hτB))), hyhull⟩
      · obtain ⟨C, optB, hCin, _, hyhull⟩ :=
          hcov_int (signCard (signVec (LS m) y)) y hySm
            (lt_of_le_of_ne hy_bounds.1 (Ne.symm hym))
            (lt_of_le_of_ne hy_bounds.2 hym1) le_rfl
        cases optB with
        | none =>
          refine ⟨C.image (bS m), ?_, hyhull⟩
          simp only [sliceFaces, Finset.mem_union, Finset.mem_image]
          exact Or.inl (Or.inl (Or.inr ⟨C, hCin, rfl⟩))
        | some τB =>
          obtain ⟨hτB_mem | hτB_mem, hτB_cl, hyhull'⟩ := hyhull
          · refine ⟨τB ∪ C.image (bS m), ?_, hyhull'⟩
            simp only [sliceFaces, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
              Finset.mem_product]
            exact Or.inl (Or.inr ⟨(τB, C), ⟨⟨hτB_mem, hCin⟩, hτB_cl⟩, rfl⟩)
          · refine ⟨τB ∪ C.image (bS m), ?_, hyhull'⟩
            simp only [sliceFaces, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
              Finset.mem_product]
            exact Or.inr ⟨(τB, C), ⟨⟨hτB_mem, hCin⟩, hτB_cl⟩, rfl⟩
  -- Global uniqueness of positive convex combinations across all slices
  have hTB_uniq : ∀ (k : ℕ) {τ₁ τ₂ : Finset (ℕ →₀ ℝ)}, τ₁ ∈ TB k → τ₂ ∈ TB k →
      ∀ {w₁ w₂ : (ℕ →₀ ℝ) → ℝ},
      (∀ v ∈ τ₁, 0 < w₁ v) → ∑ v ∈ τ₁, w₁ v = 1 →
      (∀ v ∈ τ₂, 0 < w₂ v) → ∑ v ∈ τ₂, w₂ v = 1 →
      ∑ v ∈ τ₁, w₁ v • v = ∑ v ∈ τ₂, w₂ v • v → τ₁ = τ₂ := by
    intro k τ₁ τ₂ hτ₁ hτ₂ w₁ w₂ hw₁p hw₁s hw₂p hw₂s hsum
    obtain ⟨C₁, hne₁, hch₁, hval₁, rfl⟩ := (hTB_mem_iff k τ₁).mp hτ₁
    obtain ⟨C₂, hne₂, hch₂, hval₂, rfl⟩ := (hTB_mem_iff k τ₂).mp hτ₂
    have hinj₁ : Set.InjOn (bB k) (C₁ : Set _) := fun a ha c hc heq =>
      (hbB_spec k a (hval₁ a ha)).1.symm.trans (heq ▸ (hbB_spec k c (hval₁ c hc)).1)
    have hinj₂ : Set.InjOn (bB k) (C₂ : Set _) := fun a ha c hc heq =>
      (hbB_spec k a (hval₂ a ha)).1.symm.trans (heq ▸ (hbB_spec k c (hval₂ c hc)).1)
    have hCeq := barycentric_sign_unique (C₁.card + C₂.card) le_rfl hne₁ hne₂ hch₁ hch₂
      (fun η hη => (hbB_spec k η (hval₁ η hη)).1) (fun η hη => (hbB_spec k η (hval₂ η hη)).1)
      (fun η hη => hw₁p _ (Finset.mem_image_of_mem _ hη))
      (by rwa [← Finset.sum_image (fun a ha c hc h => hinj₁ ha hc h)])
      (fun η hη => hw₂p _ (Finset.mem_image_of_mem _ hη))
      (by rwa [← Finset.sum_image (fun a ha c hc h => hinj₂ ha hc h)])
      (by
        rw [← Finset.sum_image (f := fun v => w₁ v • v) (fun a ha c hc h => hinj₁ ha hc h),
            ← Finset.sum_image (f := fun v => w₂ v • v) (fun a ha c hc h => hinj₂ ha hc h)]
        exact hsum)
    rw [hCeq]
  have hglobal_uniq : ∀ (N : ℕ) {m₁ m₂ : ℕ} {τ₁ τ₂ : Finset (ℕ →₀ ℝ)},
      τ₁.card + τ₂.card ≤ N →
      τ₁ ∈ sliceFaces m₁ → τ₂ ∈ sliceFaces m₂ →
      ∀ {w₁ w₂ : (ℕ →₀ ℝ) → ℝ},
      (∀ v ∈ τ₁, 0 < w₁ v) → ∑ v ∈ τ₁, w₁ v = 1 →
      (∀ v ∈ τ₂, 0 < w₂ v) → ∑ v ∈ τ₂, w₂ v = 1 →
      ∑ v ∈ τ₁, w₁ v • v = ∑ v ∈ τ₂, w₂ v • v → τ₁ = τ₂ := by
    intro N
    induction N with
    | zero =>
      intro m₁ m₂ τ₁ τ₂ hcard hτ₁
      have := Finset.card_pos.mpr (hslice_ne m₁ τ₁ hτ₁)
      omega
    | succ N ih =>
      intro m₁ m₂ τ₁ τ₂ hcard hτ₁ hτ₂ w₁ w₂ hw₁p hw₁s hw₂p hw₂s hsum
      let y : ℕ →₀ ℝ := ∑ v ∈ τ₁, w₁ v • v
      have hy0_eq1 : y 0 = ∑ v ∈ τ₁, w₁ v * v 0 := by
        dsimp only [y]
        rw [Finsupp.finsetSum_apply]
        exact Finset.sum_congr rfl fun v _ => Finsupp.smul_apply _ _ _
      have hy0_eq2 : y 0 = ∑ v ∈ τ₂, w₂ v * v 0 := by
        have hy2 : y = ∑ v ∈ τ₂, w₂ v • v := hsum
        rw [hy2, Finsupp.finsetSum_apply]
        exact Finset.sum_congr rfl fun v _ => Finsupp.smul_apply _ _ _
      have hy0_bounds1 : (m₁ : ℝ) ≤ y 0 ∧ y 0 ≤ (m₁ : ℝ) + 1 := by
        rw [hy0_eq1]
        constructor
        · calc (m₁ : ℝ) = ∑ v ∈ τ₁, w₁ v * (m₁ : ℝ) := by rw [← Finset.sum_mul, hw₁s, one_mul]
            _ ≤ ∑ v ∈ τ₁, w₁ v * v 0 := Finset.sum_le_sum fun v hv =>
                mul_le_mul_of_nonneg_left (hslice_bounds m₁ τ₁ hτ₁ v hv).1 (hw₁p v hv).le
        · calc ∑ v ∈ τ₁, w₁ v * v 0 ≤ ∑ v ∈ τ₁, w₁ v * ((m₁ : ℝ) + 1) := Finset.sum_le_sum fun v hv =>
                mul_le_mul_of_nonneg_left (hslice_bounds m₁ τ₁ hτ₁ v hv).2 (hw₁p v hv).le
            _ = (m₁ : ℝ) + 1 := by rw [← Finset.sum_mul, hw₁s, one_mul]
      have hy0_bounds2 : (m₂ : ℝ) ≤ y 0 ∧ y 0 ≤ (m₂ : ℝ) + 1 := by
        rw [hy0_eq2]
        constructor
        · calc (m₂ : ℝ) = ∑ v ∈ τ₂, w₂ v * (m₂ : ℝ) := by rw [← Finset.sum_mul, hw₂s, one_mul]
            _ ≤ ∑ v ∈ τ₂, w₂ v * v 0 := Finset.sum_le_sum fun v hv =>
                mul_le_mul_of_nonneg_left (hslice_bounds m₂ τ₂ hτ₂ v hv).1 (hw₂p v hv).le
        · calc ∑ v ∈ τ₂, w₂ v * v 0 ≤ ∑ v ∈ τ₂, w₂ v * ((m₂ : ℝ) + 1) := Finset.sum_le_sum fun v hv =>
                mul_le_mul_of_nonneg_left (hslice_bounds m₂ τ₂ hτ₂ v hv).2 (hw₂p v hv).le
            _ = (m₂ : ℝ) + 1 := by rw [← Finset.sum_mul, hw₂s, one_mul]
      -- Helper: if all vertices of τ ∈ sliceFaces m have v 0 = k, then τ ∈ TB k
      have hpure_B : ∀ (m k : ℕ) (τ : Finset (ℕ →₀ ℝ)), τ ∈ sliceFaces m →
          (∀ v ∈ τ, v 0 = (k : ℝ)) → τ ∈ TB k := by
        intro m k τ hτ hv0
        have hnoI : ∀ C ∈ chainsI m, ∀ v ∈ C.image (bS m), v ∈ τ → False := by
          intro C hC v hvC hvτ
          obtain ⟨σ, hσC, rfl⟩ := Finset.mem_image.mp hvC
          have hsp := hbS_spec m σ ((Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1) hσC)
          have hvk := hv0 _ hvτ
          have h1 : (m : ℝ) < (k : ℝ) := by linarith [hsp.2.1]
          have h2 : (k : ℝ) < (m : ℝ) + 1 := by linarith [hsp.2.2]
          have h1' : m < k := Nat.cast_lt.mp h1
          have h2' : k < m + 1 := by exact_mod_cast h2
          omega
        simp only [sliceFaces, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_product] at hτ
        rcases hτ with (((h1 | h2) | ⟨C, hC, rfl⟩) | ⟨⟨τB, C⟩, ⟨⟨_, hC⟩, _⟩, rfl⟩) |
          ⟨⟨τB, C⟩, ⟨⟨_, hC⟩, _⟩, rfl⟩
        · obtain ⟨v, hv⟩ := hslice_ne m τ (by simp only [sliceFaces, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl h1))))
          have hm_eq : (m : ℝ) = (k : ℝ) := (hTB_zero m τ h1 v hv).symm.trans (hv0 v hv)
          have : m = k := Nat.cast_injective hm_eq
          rwa [← this]
        · obtain ⟨v, hv⟩ := hslice_ne m τ (by simp only [sliceFaces, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inr h2))))
          have hm_eq : ((m + 1 : ℕ) : ℝ) = (k : ℝ) := (hTB_zero (m + 1) τ h2 v hv).symm.trans (hv0 v hv)
          have : m + 1 = k := Nat.cast_injective hm_eq
          rwa [← this]
        · obtain ⟨σ, hσ⟩ := (Finset.mem_filter.mp hC).2.1
          exact (hnoI C hC (bS m σ) (Finset.mem_image_of_mem _ hσ) (Finset.mem_image_of_mem _ hσ)).elim
        · obtain ⟨σ, hσ⟩ := (Finset.mem_filter.mp hC).2.1
          exact (hnoI C hC (bS m σ) (Finset.mem_image_of_mem _ hσ)
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hσ))).elim
        · obtain ⟨σ, hσ⟩ := (Finset.mem_filter.mp hC).2.1
          exact (hnoI C hC (bS m σ) (Finset.mem_image_of_mem _ hσ)
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hσ))).elim
      -- Helper: if y 0 = k (integer), then all vertices of τ have v 0 = k
      have hall_eq_k : ∀ (m k : ℕ) (τ : Finset (ℕ →₀ ℝ)) (w : (ℕ →₀ ℝ) → ℝ),
          τ ∈ sliceFaces m → (∀ v ∈ τ, 0 < w v) → ∑ v ∈ τ, w v = 1 →
          ∑ v ∈ τ, w v * v 0 = (k : ℝ) → ∀ v ∈ τ, v 0 = (k : ℝ) := by
        intro m k τ w hτ hwp hws hsumk v hv
        have hmk : (m : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ (m : ℝ) + 1 := by
          constructor
          · calc (m : ℝ) = ∑ u ∈ τ, w u * (m : ℝ) := by rw [← Finset.sum_mul, hws, one_mul]
              _ ≤ ∑ u ∈ τ, w u * u 0 := Finset.sum_le_sum fun u hu =>
                  mul_le_mul_of_nonneg_left (hslice_bounds m τ hτ u hu).1 (hwp u hu).le
              _ = (k : ℝ) := hsumk
          · calc (k : ℝ) = ∑ u ∈ τ, w u * u 0 := hsumk.symm
              _ ≤ ∑ u ∈ τ, w u * ((m : ℝ) + 1) := Finset.sum_le_sum fun u hu =>
                  mul_le_mul_of_nonneg_left (hslice_bounds m τ hτ u hu).2 (hwp u hu).le
              _ = (m : ℝ) + 1 := by rw [← Finset.sum_mul, hws, one_mul]
        have hmk_nat : m ≤ k ∧ k ≤ m + 1 := ⟨Nat.cast_le.mp hmk.1, by exact_mod_cast hmk.2⟩
        rcases Nat.eq_or_lt_of_le hmk_nat.1 with rfl | hlt
        · by_contra hne
          have hvgt : (m : ℝ) < v 0 := lt_of_le_of_ne (hslice_bounds m τ hτ v hv).1 (Ne.symm hne)
          have hstrict : ∑ u ∈ τ, w u * (m : ℝ) < ∑ u ∈ τ, w u * u 0 :=
            Finset.sum_lt_sum (fun u hu => mul_le_mul_of_nonneg_left (hslice_bounds m τ hτ u hu).1 (hwp u hu).le)
              ⟨v, hv, mul_lt_mul_of_pos_left hvgt (hwp v hv)⟩
          rw [← Finset.sum_mul, hws, one_mul, hsumk] at hstrict
          exact lt_irrefl _ hstrict
        · have hk_eq : k = m + 1 := by omega
          subst hk_eq
          by_contra hne
          have hvlt : v 0 < (m : ℝ) + 1 := lt_of_le_of_ne (hslice_bounds m τ hτ v hv).2
            (by push_cast at hne; exact hne)
          have hstrict : ∑ u ∈ τ, w u * u 0 < ∑ u ∈ τ, w u * ((m : ℝ) + 1) :=
            Finset.sum_lt_sum (fun u hu => mul_le_mul_of_nonneg_left (hslice_bounds m τ hτ u hu).2 (hwp u hu).le)
              ⟨v, hv, mul_lt_mul_of_pos_left hvlt (hwp v hv)⟩
          rw [← Finset.sum_mul, hws, one_mul, hsumk] at hstrict
          push_cast at hstrict
          exact lt_irrefl _ hstrict
      by_cases hint : ∃ k : ℕ, y 0 = (k : ℝ)
      · obtain ⟨k, hk⟩ := hint
        have h1B : τ₁ ∈ TB k := hpure_B m₁ k τ₁ hτ₁ (hall_eq_k m₁ k τ₁ w₁ hτ₁ hw₁p hw₁s (hy0_eq1.symm.trans hk))
        have h2B : τ₂ ∈ TB k := hpure_B m₂ k τ₂ hτ₂ (hall_eq_k m₂ k τ₂ w₂ hτ₂ hw₂p hw₂s (hy0_eq2.symm.trans hk))
        exact hTB_uniq k h1B h2B hw₁p hw₁s hw₂p hw₂s hsum
      · push Not at hint
        have hm1_lt : (m₁ : ℝ) < y 0 ∧ y 0 < (m₁ : ℝ) + 1 :=
          ⟨lt_of_le_of_ne hy0_bounds1.1 (Ne.symm (hint m₁)),
           lt_of_le_of_ne hy0_bounds1.2 (by have := hint (m₁ + 1); push_cast at this; exact this)⟩
        have hm2_lt : (m₂ : ℝ) < y 0 ∧ y 0 < (m₂ : ℝ) + 1 :=
          ⟨lt_of_le_of_ne hy0_bounds2.1 (Ne.symm (hint m₂)),
           lt_of_le_of_ne hy0_bounds2.2 (by have := hint (m₂ + 1); push_cast at this; exact this)⟩
        have hmeq : m₁ = m₂ := by
          have h1 : m₁ < m₂ + 1 := by exact_mod_cast hm1_lt.1.trans hm2_lt.2
          have h2 : m₂ < m₁ + 1 := by exact_mod_cast hm2_lt.1.trans hm1_lt.2
          omega
        subst hmeq
        -- Extract top interior cell σ_top from any τ ∈ sliceFaces m₁ with y 0 ∈ (m₁, m₁ + 1)
        have htop_extract : ∀ (τ : Finset (ℕ →₀ ℝ)) (w : (ℕ →₀ ℝ) → ℝ),
            τ ∈ sliceFaces m₁ → (∀ v ∈ τ, 0 < w v) → ∑ v ∈ τ, w v = 1 →
            ∑ v ∈ τ, w v • v = y →
            ∃ σm ∈ validI m₁, bS m₁ σm ∈ τ ∧ y ∈ openCell (LS m₁) σm ∧
              (∀ v ∈ τ, v ∈ closedCell (LS m₁) σm) ∧
              ((τ.erase (bS m₁ σm)).Nonempty →
                ∃ a : Fin (MS m₁), LS m₁ a (bS m₁ σm) ≠ 0 ∧
                  ∀ v ∈ τ.erase (bS m₁ σm), LS m₁ a v = 0) := by
          intro τ w hτ hwp hws hwy
          have hnotB : τ ∉ TB m₁ ∧ τ ∉ TB (m₁ + 1) := by
            constructor
            · intro hB
              have hy0 : y 0 = (m₁ : ℝ) := by
                rw [← hwy, Finsupp.finsetSum_apply]
                have : ∑ v ∈ τ, (w v • v) 0 = ∑ v ∈ τ, w v * (m₁ : ℝ) :=
                  Finset.sum_congr rfl fun v hv => by rw [Finsupp.smul_apply, smul_eq_mul, hTB_zero m₁ τ hB v hv]
                rw [this, ← Finset.sum_mul, hws, one_mul]
              exact hint m₁ hy0
            · intro hB
              have hy0 : y 0 = ((m₁ + 1 : ℕ) : ℝ) := by
                rw [← hwy, Finsupp.finsetSum_apply]
                have : ∑ v ∈ τ, (w v • v) 0 = ∑ v ∈ τ, w v * ((m₁ + 1 : ℕ) : ℝ) :=
                  Finset.sum_congr rfl fun v hv => by rw [Finsupp.smul_apply, smul_eq_mul, hTB_zero (m₁ + 1) τ hB v hv]
                rw [this, ← Finset.sum_mul, hws, one_mul]
              exact hint (m₁ + 1) hy0
          have hfrom_chain : ∀ (C : Finset (Fin (MS m₁) → Ordering)) (τB : Finset (ℕ →₀ ℝ)),
              C ∈ chainsI m₁ →
              ((∀ v ∈ τB, v 0 = (m₁ : ℝ)) ∨ (∀ v ∈ τB, v 0 = ((m₁ + 1 : ℕ) : ℝ))) →
              (∀ σ ∈ C, ∀ v ∈ τB, v ∈ closedCell (LS m₁) σ) →
              τ = τB ∪ C.image (bS m₁) →
              ∃ σm ∈ validI m₁, bS m₁ σm ∈ τ ∧ y ∈ openCell (LS m₁) σm ∧
                (∀ v ∈ τ, v ∈ closedCell (LS m₁) σm) ∧
                ((τ.erase (bS m₁ σm)).Nonempty →
                  ∃ a : Fin (MS m₁), LS m₁ a (bS m₁ σm) ≠ 0 ∧
                    ∀ v ∈ τ.erase (bS m₁ σm), LS m₁ a v = 0) := by
            intro C τB hC hB0 hBcl hτeq
            obtain ⟨σm, hσmC, hmax⟩ := (Finset.mem_filter.mp hC).2.2.exists_max (Finset.mem_filter.mp hC).2.1
            have hσm_val : σm ∈ validI m₁ := (Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1) hσmC
            have hsp := hbS_spec m₁ σm hσm_val
            have hb_mem : bS m₁ σm ∈ τ := by
              rw [hτeq]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hσmC)
            have hall_cl : ∀ v ∈ τ, v ∈ closedCell (LS m₁) σm := by
              intro v hv
              rw [hτeq] at hv
              rcases Finset.mem_union.mp hv with hvB | hvI
              · exact hBcl σm hσmC v hvB
              · obtain ⟨σ, hσC, rfl⟩ := Finset.mem_image.mp hvI
                have hsp' := hbS_spec m₁ σ ((Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1) hσC)
                exact closedCell_mono (hmax σ hσC) (mem_closedCell_of_mem_openCell hsp'.1.1)
            have hyopen : y ∈ openCell (LS m₁) σm := by
              rw [← hwy]
              exact mem_openCell_finset_sum (fun v hv => (hwp v hv).le) hws hall_cl
                ⟨bS m₁ σm, hb_mem, hwp _ hb_mem, hsp.1.1⟩
            refine ⟨σm, hσm_val, hb_mem, hyopen, hall_cl, fun hne_er => ?_⟩
            by_cases hC'ne : (C.erase σm).Nonempty
            · have hC'ch : IsSignChain (C.erase σm) := fun a ha c hc =>
                (Finset.mem_filter.mp hC).2.2 a (Finset.mem_of_mem_erase ha) c (Finset.mem_of_mem_erase hc)
              obtain ⟨τm, hτmC', hmax'⟩ := hC'ch.exists_max hC'ne
              have hlt : SignLt τm σm :=
                ⟨hmax τm (Finset.mem_of_mem_erase hτmC'), Finset.ne_of_mem_erase hτmC'⟩
              have hex_a : ∃ a : Fin (MS m₁), τm a = Ordering.eq ∧ σm a ≠ Ordering.eq := by
                by_contra hno; push Not at hno; apply hlt.2; funext a
                rcases hlt.1 a with hτa | hτa
                · rw [hτa, hno a hτa]
                · exact hτa
              obtain ⟨a, haτ, haσ⟩ := hex_a
              refine ⟨a, ?_, fun v hv => ?_⟩
              · have hop := (mem_openCell_iff.mp hsp.1.1) a
                cases hσa : σm a
                · simp only [hσa] at hop; exact ne_of_lt hop
                · exact (haσ hσa).elim
                · simp only [hσa] at hop; exact ne_of_gt hop
              · have hne := Finset.ne_of_mem_erase hv
                have hvin := Finset.mem_of_mem_erase hv
                rw [hτeq] at hvin
                rcases Finset.mem_union.mp hvin with hvB | hvI
                · have hcl := hBcl τm (Finset.mem_of_mem_erase hτmC') v hvB a
                  simp only [haτ] at hcl; exact hcl
                · obtain ⟨σ, hσC, rfl⟩ := Finset.mem_image.mp hvI
                  have hσne : σ ≠ σm := fun heq => hne (by rw [heq])
                  have hle := hmax' σ (Finset.mem_erase.mpr ⟨hσne, hσC⟩)
                  have hσa : σ a = Ordering.eq := by
                    rcases hle a with h | h
                    · exact h
                    · rwa [haτ] at h
                  have hop := (mem_openCell_iff.mp
                    (hbS_spec m₁ σ ((Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1) hσC)).1.1) a
                  simp only [hσa] at hop; exact hop
            · rw [Finset.not_nonempty_iff_eq_empty] at hC'ne
              have hCsing : C = {σm} := by
                ext σ; simp only [Finset.mem_singleton]
                exact ⟨fun h => by by_contra hne; exact Finset.notMem_empty σ (hC'ne ▸ Finset.mem_erase.mpr ⟨hne, h⟩),
                  fun h => h ▸ hσmC⟩
              have her_sub : τ.erase (bS m₁ σm) ⊆ τB := by
                intro v hv
                have hne := Finset.ne_of_mem_erase hv
                have hvin := Finset.mem_of_mem_erase hv
                rw [hτeq, hCsing, Finset.image_singleton] at hvin
                rcases Finset.mem_union.mp hvin with hvB | hvS
                · exact hvB
                · exact (hne (Finset.mem_singleton.mp hvS)).elim
              rcases hB0 with hB0_lo | hB0_hi
              · obtain ⟨a_lo, ha_lo⟩ := hLS_lo m₁
                exact ⟨a_lo, by rw [ha_lo]; linarith [hsp.2.1],
                  fun v hv => by rw [ha_lo, hB0_lo v (her_sub hv), sub_self]⟩
              · obtain ⟨a_hi, ha_hi⟩ := hLS_hi m₁
                exact ⟨a_hi, by rw [ha_hi]; linarith [hsp.2.2],
                  fun v hv => by rw [ha_hi, hB0_hi v (her_sub hv)]; push_cast; ring⟩
          simp only [sliceFaces, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
            Finset.mem_product] at hτ
          rcases hτ with (((h1 | h2) | ⟨C, hC, rfl⟩) | ⟨⟨τB, C⟩, ⟨⟨hτB, hC⟩, hcl⟩, rfl⟩) |
            ⟨⟨τB, C⟩, ⟨⟨hτB, hC⟩, hcl⟩, rfl⟩
          · exact (hnotB.1 h1).elim
          · exact (hnotB.2 h2).elim
          · exact hfrom_chain C ∅ hC (Or.inl fun _ hv => (Finset.notMem_empty _ hv).elim)
              (fun _ _ _ hv => (Finset.notMem_empty _ hv).elim) (Finset.empty_union _).symm
          · exact hfrom_chain C τB hC (Or.inl fun v hv => hTB_zero m₁ τB hτB v hv) hcl rfl
          · exact hfrom_chain C τB hC (Or.inr fun v hv => hTB_zero (m₁ + 1) τB hτB v hv) hcl rfl
        obtain ⟨σ₁, hσ₁val, hb₁mem, hy₁open, hcl₁, hsep₁⟩ :=
          htop_extract τ₁ w₁ hτ₁ hw₁p hw₁s rfl
        obtain ⟨σ₂, hσ₂val, hb₂mem, hy₂open, hcl₂, hsep₂⟩ :=
          htop_extract τ₂ w₂ hτ₂ hw₂p hw₂s hsum.symm
        have hσeq : σ₁ = σ₂ := hy₁open.symm.trans hy₂open
        subst hσeq
        let p := bS m₁ σ₁
        have hp_open : p ∈ openCell (LS m₁) σ₁ := (hbS_spec m₁ σ₁ hσ₁val).1.1
        let τ₁' := τ₁.erase p
        let τ₂' := τ₂.erase p
        have hrem_props : ∀ (τ : Finset (ℕ →₀ ℝ)) (w : (ℕ →₀ ℝ) → ℝ),
            p ∈ τ → (∀ v ∈ τ, 0 < w v) → ∑ v ∈ τ, w v = 1 →
            (∀ v ∈ τ, v ∈ closedCell (LS m₁) σ₁) →
            ((τ.erase p).Nonempty → ∃ a : Fin (MS m₁), LS m₁ a p ≠ 0 ∧ ∀ v ∈ τ.erase p, LS m₁ a v = 0) →
            (τ.erase p).Nonempty →
            w p < 1 ∧
            ∑ v ∈ τ.erase p, (1 - w p)⁻¹ * w v = 1 ∧
            ((1 - w p)⁻¹ • ∑ v ∈ τ.erase p, w v • v) ∈ closedCell (LS m₁) σ₁ ∧
            ((1 - w p)⁻¹ • ∑ v ∈ τ.erase p, w v • v) ∉ openCell (LS m₁) σ₁ := by
          intro τ w hpmem hwp hws hcl hsep hne
          have hwlt : w p < 1 := by
            have hsplit := (Finset.add_sum_erase τ w hpmem).symm
            have hpos : 0 < ∑ v ∈ τ.erase p, w v :=
              Finset.sum_pos (fun v hv => hwp v (Finset.mem_of_mem_erase hv)) hne
            linarith
          have hrem1 : ∑ v ∈ τ.erase p, (1 - w p)⁻¹ * w v = 1 := by
            rw [← Finset.mul_sum]
            have : ∑ v ∈ τ.erase p, w v = 1 - w p := by
              have := (Finset.add_sum_erase τ w hpmem).symm; linarith
            rw [this, inv_mul_cancel₀ (ne_of_gt (sub_pos.mpr hwlt))]
          let z := (1 - w p)⁻¹ • ∑ v ∈ τ.erase p, w v • v
          have hz_eq : z = ∑ v ∈ τ.erase p, ((1 - w p)⁻¹ * w v) • v := by
            dsimp only [z]; rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [mul_smul]
          have hzc : z ∈ closedCell (LS m₁) σ₁ := by
            rw [hz_eq]
            exact (closedCell_convex (LS m₁) σ₁).sum_mem
              (fun v hv => mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hwlt).le)
                (hwp v (Finset.mem_of_mem_erase hv)).le)
              hrem1 (fun v hv => hcl v (Finset.mem_of_mem_erase hv))
          have hzno : z ∉ openCell (LS m₁) σ₁ := by
            intro hzop
            obtain ⟨a, hap_ne, hav_zero⟩ := hsep hne
            have hLaz : LS m₁ a z = 0 := by
              rw [hz_eq, affine_sum_apply (LS m₁ a) (τ.erase p) _ (fun v => v) hrem1]
              exact Finset.sum_eq_zero fun v hv => by rw [hav_zero v hv, mul_zero]
            have h1 := (mem_openCell_iff.mp hzop) a
            have h2 := (mem_openCell_iff.mp hp_open) a
            cases hσa : σ₁ a <;> simp only [hσa] at h1 h2
            · linarith
            · exact hap_ne h2
            · linarith
          exact ⟨hwlt, hrem1, hzc, hzno⟩
        by_cases h1e : τ₁'.Nonempty
        · by_cases h2e : τ₂'.Nonempty
          · obtain ⟨hw1lt, hrem1, hz1c, hz1no⟩ := hrem_props τ₁ w₁ hb₁mem hw₁p hw₁s hcl₁ hsep₁ h1e
            obtain ⟨hw2lt, hrem2, hz2c, hz2no⟩ := hrem_props τ₂ w₂ hb₂mem hw₂p hw₂s hcl₂ hsep₂ h2e
            let z₁ := (1 - w₁ p)⁻¹ • ∑ v ∈ τ₁', w₁ v • v
            let z₂ := (1 - w₂ p)⁻¹ • ∑ v ∈ τ₂', w₂ v • v
            have hsum1_eq : ∑ v ∈ τ₁, w₁ v • v = w₁ p • p + (1 - w₁ p) • z₁ := by
              rw [← Finset.add_sum_erase τ₁ _ hb₁mem]
              dsimp only [z₁, τ₁']
              rw [smul_smul, mul_inv_cancel₀ (ne_of_gt (sub_pos.mpr hw1lt)), one_smul]
            have hsum2_eq : ∑ v ∈ τ₂, w₂ v • v = w₂ p • p + (1 - w₂ p) • z₂ := by
              rw [← Finset.add_sum_erase τ₂ _ hb₂mem]
              dsimp only [z₂, τ₂']
              rw [smul_smul, mul_inv_cancel₀ (ne_of_gt (sub_pos.mpr hw2lt)), one_smul]
            have hray := ray_uniqueness_signCell hp_open hz1c hz2c hz1no hz2no
              ⟨(hw₁p p hb₁mem).le, hw1lt.le⟩ ⟨(hw₂p p hb₂mem).le, hw2lt.le⟩
              (by rw [← hsum1_eq, ← hsum2_eq, hsum])
            have hz_eq : z₁ = z₂ := hray.2 hw1lt
            have hz1_s : z₁ = ∑ v ∈ τ₁', ((1 - w₁ p)⁻¹ * w₁ v) • v := by
              dsimp only [z₁]; rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [mul_smul]
            have hz2_s : z₂ = ∑ v ∈ τ₂', ((1 - w₂ p)⁻¹ * w₂ v) • v := by
              dsimp only [z₂]; rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [mul_smul]
            rw [hz1_s, hz2_s] at hz_eq
            have hcard' : τ₁'.card + τ₂'.card ≤ N := by
              have hc1 : τ₁'.card = τ₁.card - 1 := Finset.card_erase_of_mem hb₁mem
              have hc2 : τ₂'.card = τ₂.card - 1 := Finset.card_erase_of_mem hb₂mem
              have hp1 : 0 < τ₁.card := Finset.card_pos.mpr ⟨p, hb₁mem⟩
              have hp2 : 0 < τ₂.card := Finset.card_pos.mpr ⟨p, hb₂mem⟩
              omega
            have hτ'eq := ih hcard'
              (hslice_down m₁ hτ₁ (Finset.erase_subset p τ₁) h1e)
              (hslice_down m₁ hτ₂ (Finset.erase_subset p τ₂) h2e)
              (fun v hv => mul_pos (inv_pos.mpr (sub_pos.mpr hw1lt))
                (hw₁p v (Finset.mem_of_mem_erase hv))) hrem1
              (fun v hv => mul_pos (inv_pos.mpr (sub_pos.mpr hw2lt))
                (hw₂p v (Finset.mem_of_mem_erase hv))) hrem2 hz_eq
            have h1 : insert p τ₁' = τ₁ := Finset.insert_erase hb₁mem
            have h2 : insert p τ₂' = τ₂ := Finset.insert_erase hb₂mem
            rw [← h1, ← h2, hτ'eq]
          · exfalso
            rw [Finset.not_nonempty_iff_eq_empty] at h2e
            have hτ2_sing : τ₂ = {p} := by
              ext v; simp only [Finset.mem_singleton]
              exact ⟨fun h => by by_contra hne; exact Finset.notMem_empty v (h2e ▸ Finset.mem_erase.mpr ⟨hne, h⟩),
                fun h => h ▸ hb₂mem⟩
            have hw2_1 : w₂ p = 1 := by simpa [hτ2_sing] using hw₂s
            have hsum2 : ∑ v ∈ τ₂, w₂ v • v = p := by simp [hτ2_sing, hw2_1]
            obtain ⟨hw1lt, _, _, hz1no⟩ := hrem_props τ₁ w₁ hb₁mem hw₁p hw₁s hcl₁ hsep₁ h1e
            let z₁ := (1 - w₁ p)⁻¹ • ∑ v ∈ τ₁', w₁ v • v
            have hsum1_eq : ∑ v ∈ τ₁, w₁ v • v = w₁ p • p + (1 - w₁ p) • z₁ := by
              rw [← Finset.add_sum_erase τ₁ _ hb₁mem]
              dsimp only [z₁, τ₁']
              rw [smul_smul, mul_inv_cancel₀ (ne_of_gt (sub_pos.mpr hw1lt)), one_smul]
            have hz1_eq_p : z₁ = p := by
              have h1 : (1 - w₁ p) • z₁ = (1 - w₁ p) • p := by
                have := congr_arg (fun v => v - w₁ p • p) (hsum1_eq.symm.trans (hsum.trans hsum2))
                rw [add_sub_cancel_left] at this
                rw [this, sub_smul, one_smul]
              have h2 := congr_arg (fun v => (1 - w₁ p)⁻¹ • v) h1
              simpa only [smul_smul, inv_mul_cancel₀ (ne_of_gt (sub_pos.mpr hw1lt)), one_smul] using h2
            exact hz1no (show z₁ ∈ openCell (LS m₁) σ₁ by rw [hz1_eq_p]; exact hp_open)
        · rw [Finset.not_nonempty_iff_eq_empty] at h1e
          have hτ1_sing : τ₁ = {p} := by
            ext v; simp only [Finset.mem_singleton]
            exact ⟨fun h => by by_contra hne; exact Finset.notMem_empty v (h1e ▸ Finset.mem_erase.mpr ⟨hne, h⟩),
              fun h => h ▸ hb₁mem⟩
          by_cases h2e : τ₂'.Nonempty
          · exfalso
            have hw1_1 : w₁ p = 1 := by simpa [hτ1_sing] using hw₁s
            have hsum1 : ∑ v ∈ τ₁, w₁ v • v = p := by simp [hτ1_sing, hw1_1]
            obtain ⟨hw2lt, _, _, hz2no⟩ := hrem_props τ₂ w₂ hb₂mem hw₂p hw₂s hcl₂ hsep₂ h2e
            let z₂ := (1 - w₂ p)⁻¹ • ∑ v ∈ τ₂', w₂ v • v
            have hsum2_eq : ∑ v ∈ τ₂, w₂ v • v = w₂ p • p + (1 - w₂ p) • z₂ := by
              rw [← Finset.add_sum_erase τ₂ _ hb₂mem]
              dsimp only [z₂, τ₂']
              rw [smul_smul, mul_inv_cancel₀ (ne_of_gt (sub_pos.mpr hw2lt)), one_smul]
            have hz2_eq_p : z₂ = p := by
              have h1 : (1 - w₂ p) • z₂ = (1 - w₂ p) • p := by
                have := congr_arg (fun v => v - w₂ p • p) (hsum2_eq.symm.trans (hsum.symm.trans hsum1))
                rw [add_sub_cancel_left] at this
                rw [this, sub_smul, one_smul]
              have h2 := congr_arg (fun v => (1 - w₂ p)⁻¹ • v) h1
              simpa only [smul_smul, inv_mul_cancel₀ (ne_of_gt (sub_pos.mpr hw2lt)), one_smul] using h2
            exact hz2no (show z₂ ∈ openCell (LS m₁) σ₁ by rw [hz2_eq_p]; exact hp_open)
          · rw [Finset.not_nonempty_iff_eq_empty] at h2e
            have hτ2_sing : τ₂ = {p} := by
              ext v; simp only [Finset.mem_singleton]
              exact ⟨fun h => by by_contra hne; exact Finset.notMem_empty v (h2e ▸ Finset.mem_erase.mpr ⟨hne, h⟩),
                fun h => h ▸ hb₂mem⟩
            rw [hτ1_sing, hτ2_sing]
  -- Assemble GlobalTriangulation
  let allFaces : Set (Finset (ℕ →₀ ℝ)) := ⋃ m : ℕ, (sliceFaces m : Set (Finset (ℕ →₀ ℝ)))
  have hall_down : ∀ {s t : Finset (ℕ →₀ ℝ)}, s ∈ allFaces → t ⊆ s → t.Nonempty → t ∈ allFaces := by
    intro s t hs hts ht
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hs
    exact Set.mem_iUnion.mpr ⟨m, hslice_down m hm hts ht⟩
  let K : Geometry.SimplicialComplex ℝ (ℕ →₀ ℝ) :=
    { faces := allFaces
      isRelLowerSet_faces := fun {s} hs => by
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hs
        exact ⟨hslice_ne m s hm, fun t hts ht => Set.mem_iUnion.mpr ⟨m, hslice_down m hm hts ht⟩⟩
      indep := fun {s} hs => by
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hs
        exact hslice_indep m s hm
      inter_subset_convexHull := fun {s t} hs ht => by
        rw [← Finset.coe_inter]
        exact convexHull_inter_of_unique_pos hall_down
          (fun {s' t'} hs' ht' {w₁ w₂} h1p h1s h2p h2s hsum => by
            obtain ⟨m₁, hm₁⟩ := Set.mem_iUnion.mp hs'
            obtain ⟨m₂, hm₂⟩ := Set.mem_iUnion.mp ht'
            exact hglobal_uniq (s'.card + t'.card) le_rfl hm₁ hm₂ h1p h1s h2p h2s hsum)
          hs ht }
  have hKspace : K.space = Set.range emb.Φ := by
    ext y
    simp only [Geometry.SimplicialComplex.mem_space_iff, K, allFaces, Set.mem_iUnion,
      Finset.mem_coe, Set.mem_range]
    constructor
    · rintro ⟨τ, ⟨m, hm⟩, hyτ⟩
      obtain ⟨x, _, rfl⟩ := hslice_sub_range m τ hm hyτ
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      let m := Nat.floor (emb.Φ x 0)
      have hm_le : (m : ℝ) ≤ emb.Φ x 0 := Nat.floor_le (emb.rho_nonneg x)
      have hm_lt : emb.Φ x 0 < (m : ℝ) + 1 := Nat.lt_floor_add_one (emb.Φ x 0)
      obtain ⟨τ, hτ, hyτ⟩ := hslice_cov m (emb.Φ x) ⟨x, ⟨hm_le, hm_lt.le⟩, rfl⟩
      exact ⟨τ, ⟨m, hτ⟩, hyτ⟩
  exact ⟨{
    K := K
    space_eq := hKspace
    sliceFaces := sliceFaces
    faces_eq := rfl
    slice_bounds := hslice_bounds
  }⟩

/-! ### Section 6: Open stars, matching cone triangulations, and PL good open covers -/

/-- If `f` agrees locally on finitely many closed polyhedra covering a neighborhood of each `x ∈ U`
with globally PL functions, then `f` is PL on `U`. -/
lemma isPLOn_of_finite_polyhedra_cover {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : (Fin m → ℝ) → E} {U : Set (Fin m → ℝ)}
    (hcov : ∀ x ∈ U, ∃ (r : ℕ) (P : Fin r → Set (Fin m → ℝ))
      (g : Fin r → (Fin m → ℝ) → E),
      (∀ j, IsClosedPolyhedron (P j)) ∧
      (⋃ j, P j) ∈ nhds x ∧
      (∀ j, P j ⊆ U) ∧
      (∀ j, Set.EqOn f (g j) (P j)) ∧
      (∀ j, IsPLOn (g j) Set.univ)) :
    IsPLOn f U := by
  classical
  intro x hx
  obtain ⟨r, P, g, hPpoly, hPnhds, hPsub, hPeq, hgpl⟩ := hcov x hx
  have hQex : ∀ j : Fin r, ∃ (s : ℕ) (Q : Fin s → Set (Fin m → ℝ))
      (A : Fin s → (Fin m → ℝ) →ᵃ[ℝ] E),
      (∀ k, IsClosedPolyhedron (Q k)) ∧ (⋃ k, Q k) ∈ nhds x ∧
      (∀ k, Set.EqOn (g j) (A k) (Q k)) := by
    intro j
    obtain ⟨s, Q, A, h1, h2, _, h4⟩ := hgpl j x (Set.mem_univ x)
    exact ⟨s, Q, A, h1, h2, h4⟩
  choose s Q A hQpoly hQnhds hQeq using hQex
  let Idx := Σ j : Fin r, Fin (s j)
  let e : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
  refine ⟨Fintype.card Idx,
    fun idx => P (e.symm idx).1 ∩ Q (e.symm idx).1 (e.symm idx).2,
    fun idx => A (e.symm idx).1 (e.symm idx).2,
    ?_, ?_, ?_, ?_⟩
  · intro idx
    exact isClosedPolyhedron_inter (hPpoly _) (hQpoly _ _)
  · have hnhds : (⋃ j, P j) ∩ (⋂ j : Fin r, ⋃ k : Fin (s j), Q j k) ∈ nhds x :=
      Filter.inter_mem hPnhds (Filter.iInter_mem.mpr fun j => hQnhds j)
    refine Filter.mem_of_superset hnhds fun y hy => ?_
    obtain ⟨j, hyP⟩ := Set.mem_iUnion.mp hy.1
    obtain ⟨k, hyQ⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hy.2 j)
    refine Set.mem_iUnion.mpr ⟨e ⟨j, k⟩, ?_⟩
    rw [Equiv.symm_apply_apply]
    exact ⟨hyP, hyQ⟩
  · intro idx
    exact Set.inter_subset_left.trans (hPsub _)
  · intro idx y hy
    exact (hPeq _ hy.1).trans (hQeq _ _ hy.2)

lemma isPLOn_smul_vec {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : (Fin m → ℝ) → ℝ} {U : Set (Fin m → ℝ)} (v : E) (hf : IsPLOn f U) :
    IsPLOn (fun x => f x • v) U :=
  isPLOn_comp_affine_left (LinearMap.toSpanSingleton ℝ E v).toAffineMap hf

/-- Build a PL structomorphism `U ≃_PL ℝ^n` from a homeomorphism `h : U ≃ₜ (Fin n → ℝ)` and
local PL conditions in both directions against charts of `X`. -/
noncomputable def structomorph_of_pl_homeomorph {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℝ) X] [HasGroupoid X (plGroupoid n)]
    (U : TopologicalSpace.Opens X) (h : U ≃ₜ (Fin n → ℝ))
    (H : X → (Fin n → ℝ)) (hH : ∀ x : U, H (x : X) = h x)
    (hfwd : ∀ x : U, IsPLOn (fun v => H ((chartAt (Fin n → ℝ) (x : X)).symm v))
      ((chartAt (Fin n → ℝ) (x : X)).target ∩
        (chartAt (Fin n → ℝ) (x : X)).symm ⁻¹' (U : Set X)))
    (hbwd : ∀ x : U, IsPLOn (fun u => chartAt (Fin n → ℝ) (x : X) ((h.symm u : U) : X))
      ((fun u => ((h.symm u : U) : X)) ⁻¹' (chartAt (Fin n → ℝ) (x : X)).source)) :
    Structomorph (plGroupoid n) U (Fin n → ℝ) where
  toHomeomorph := h
  mem_groupoid := by
    intro c c' hc hc'
    have hUne : Nonempty U := ⟨h.symm 0⟩
    obtain ⟨x, rfl⟩ := TopologicalSpace.Opens.chart_eq hUne hc
    have hc'_eq : c' = OpenPartialHomeomorph.refl (Fin n → ℝ) := by
      simpa [atlas] using hc'
    subst hc'_eq
    let e := chartAt (Fin n → ℝ) (x : X)
    let f := (e.subtypeRestr hUne).symm ≫ₕ h.toOpenPartialHomeomorph ≫ₕ
      OpenPartialHomeomorph.refl (Fin n → ℝ)
    change IsPLOn f f.source ∧ IsPLOn f.symm f.target
    constructor
    · have hsrc_sub : f.source ⊆ e.target ∩ e.symm ⁻¹' (U : Set X) := by
        intro v hv
        have hv1 : v ∈ (e.subtypeRestr hUne).target := by
          simpa [f, OpenPartialHomeomorph.trans_source] using hv
        refine ⟨e.subtypeRestr_target_subset hUne hv1, ?_⟩
        change e.symm v ∈ (U : Set X)
        rw [← e.subtypeRestr_symm_apply hUne hv1]
        exact ((e.subtypeRestr hUne).symm v).2
      have hsrc_open : IsOpen f.source := f.open_source
      refine isPLOn_congr (isPLOn_mono (hfwd x) hsrc_sub hsrc_open) ?_
      intro v hv
      have hv1 : v ∈ (e.subtypeRestr hUne).target := by
        simpa [f, OpenPartialHomeomorph.trans_source] using hv
      change h ((e.subtypeRestr hUne).symm v) = H (e.symm v)
      rw [← hH ((e.subtypeRestr hUne).symm v)]
      exact congr_arg H (e.subtypeRestr_symm_apply hUne hv1)
    · have htgt_sub : f.target ⊆ (fun u => ((h.symm u : U) : X)) ⁻¹' e.source := by
        intro u hu
        have hu1 : h.symm u ∈ (e.subtypeRestr hUne).source := by
          simpa [f, OpenPartialHomeomorph.trans_target] using hu
        rw [e.subtypeRestr_source] at hu1
        exact hu1
      have htgt_open : IsOpen f.target := f.open_target
      refine isPLOn_congr (isPLOn_mono (hbwd x) htgt_sub htgt_open) ?_
      intro u _
      change (e.subtypeRestr hUne) (h.symm u) = e ((h.symm u : U) : X)
      rw [e.subtypeRestr_coe hUne]
      rfl

/-- Canonical PL structomorphism identifying an open subset `V` of an open submanifold `C ⊆ X`
with its image `V'` as an open submanifold of `X`. -/
noncomputable def structomorph_opens_subtype {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℝ) X] [HasGroupoid X (plGroupoid n)]
    (C : TopologicalSpace.Opens X) (V : TopologicalSpace.Opens C)
    (V' : TopologicalSpace.Opens X) (hV' : (V' : Set X) = Subtype.val '' (V : Set C)) :
    Structomorph (plGroupoid n) V' V := by
  let φ : V' ≃ₜ V :=
    { toFun := fun x =>
        have hx : x.1 ∈ Subtype.val '' (V : Set C) := by rw [← hV']; exact x.2
        have hmemC : x.1 ∈ C := by
          obtain ⟨⟨y, hyC⟩, _, hy⟩ := hx
          exact hy ▸ hyC
        ⟨⟨x.1, hmemC⟩,
          by
            obtain ⟨⟨y, hyC⟩, hyV, hy⟩ := hx
            change (⟨x.1, hmemC⟩ : C) ∈ (V : Set C)
            have heq : (⟨x.1, hmemC⟩ : C) = ⟨y, hyC⟩ := Subtype.ext hy.symm
            rw [heq]
            exact hyV⟩
      invFun := fun y =>
        ⟨y.1.1, by
          change y.1.1 ∈ (V' : Set X)
          rw [hV']
          exact ⟨y.1, y.2, rfl⟩⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun y => Subtype.ext (Subtype.ext rfl)
      continuous_toFun :=
        (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  refine { toHomeomorph := φ, mem_groupoid := ?_ }
  intro c c' hc hc'
  by_cases hV'ne : Nonempty V'
  · have hVne : Nonempty V := ⟨φ hV'ne.some⟩
    have hCne : Nonempty C := ⟨(φ hV'ne.some).1⟩
    obtain ⟨x, rfl⟩ := TopologicalSpace.Opens.chart_eq hV'ne hc
    obtain ⟨y, rfl⟩ := TopologicalSpace.Opens.chart_eq hVne hc'
    let ex := chartAt (Fin n → ℝ) (x : X)
    let ey := chartAt (Fin n → ℝ) ((y : C) : X)
    have hcomp : ex.symm ≫ₕ ey ∈ plGroupoid n :=
      HasGroupoid.compatible (chart_mem_atlas (Fin n → ℝ) (x : X))
        (chart_mem_atlas (Fin n → ℝ) ((y : C) : X))
    let f := (ex.subtypeRestr hV'ne).symm ≫ₕ φ.toOpenPartialHomeomorph ≫ₕ
      ((ey.subtypeRestr hCne).subtypeRestr hVne)
    change IsPLOn f f.source ∧ IsPLOn f.symm f.target
    constructor
    · have hsrc_sub : f.source ⊆ (ex.symm ≫ₕ ey).source := by
        intro v hv
        simp only [f, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
          Homeomorph.toOpenPartialHomeomorph_source, Set.mem_inter_iff, Set.mem_preimage,
          Set.mem_univ, true_and] at hv
        have hv_t : v ∈ ex.target := ex.subtypeRestr_target_subset hV'ne hv.1
        have hval : (((ex.subtypeRestr hV'ne).symm v : V') : X) = ex.symm v :=
          ex.subtypeRestr_symm_apply hV'ne hv.1
        have hv_s : ex.symm v ∈ ey.source := by
          have h2 : φ ((ex.subtypeRestr hV'ne).symm v) ∈ ((ey.subtypeRestr hCne).subtypeRestr hVne).source := hv.2
          rw [OpenPartialHomeomorph.subtypeRestr_source, Set.mem_preimage,
            OpenPartialHomeomorph.subtypeRestr_source, Set.mem_preimage] at h2
          have hφv : (((φ ((ex.subtypeRestr hV'ne).symm v) : V) : C) : X) = ex.symm v := hval
          rwa [hφv] at h2
        exact ⟨hv_t, hv_s⟩
      refine isPLOn_congr (isPLOn_mono hcomp.1 hsrc_sub f.open_source) ?_
      intro v hv
      have hv1 : v ∈ (ex.subtypeRestr hV'ne).target := by
        have := hv
        simp only [f, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
          Set.mem_inter_iff] at this
        exact this.1
      change ((ey.subtypeRestr hCne).subtypeRestr hVne) (φ ((ex.subtypeRestr hV'ne).symm v)) =
        ey (ex.symm v)
      rw [OpenPartialHomeomorph.subtypeRestr_coe, Set.domRestrict_apply,
        OpenPartialHomeomorph.subtypeRestr_coe, Set.domRestrict_apply]
      exact congr_arg ey (ex.subtypeRestr_symm_apply hV'ne hv1)
    · have htgt_sub : f.target ⊆ (ex.symm ≫ₕ ey).target := by
        intro u hu
        simp only [f, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
          Homeomorph.toOpenPartialHomeomorph_target, Set.mem_inter_iff, Set.mem_preimage,
          Set.mem_univ, and_true] at hu
        have hu_t : u ∈ ey.target :=
          ey.subtypeRestr_target_subset hCne ((ey.subtypeRestr hCne).subtypeRestr_target_subset hVne hu.1)
        have hval1 : ((((ey.subtypeRestr hCne).subtypeRestr hVne).symm u : V) : C) =
            (ey.subtypeRestr hCne).symm u :=
          (ey.subtypeRestr hCne).subtypeRestr_symm_apply hVne hu.1
        have hval2 : (((ey.subtypeRestr hCne).symm u : C) : X) = ey.symm u :=
          ey.subtypeRestr_symm_apply hCne ((ey.subtypeRestr hCne).subtypeRestr_target_subset hVne hu.1)
        have hval : (((((ey.subtypeRestr hCne).subtypeRestr hVne).symm u : V) : C) : X) = ey.symm u := by
          rw [hval1, hval2]
        have hu_s : ey.symm u ∈ ex.source := by
          have h2 : φ.symm (((ey.subtypeRestr hCne).subtypeRestr hVne).symm u) ∈
              (ex.subtypeRestr hV'ne).source := hu.2
          rw [OpenPartialHomeomorph.subtypeRestr_source, Set.mem_preimage] at h2
          change (((((ey.subtypeRestr hCne).subtypeRestr hVne).symm u : V) : C) : X) ∈ ex.source at h2
          rwa [hval] at h2
        exact ⟨hu_t, hu_s⟩
      refine isPLOn_congr (isPLOn_mono hcomp.2 htgt_sub f.open_target) ?_
      intro u hu
      have hu1 : u ∈ ((ey.subtypeRestr hCne).subtypeRestr hVne).target := by
        have := hu
        simp only [f, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
          Homeomorph.toOpenPartialHomeomorph_target, Set.mem_inter_iff] at this
        exact this.1.1
      have hval1 : ((((ey.subtypeRestr hCne).subtypeRestr hVne).symm u : V) : C) =
          (ey.subtypeRestr hCne).symm u :=
        (ey.subtypeRestr hCne).subtypeRestr_symm_apply hVne hu1
      have hval2 : (((ey.subtypeRestr hCne).symm u : C) : X) = ey.symm u :=
        ey.subtypeRestr_symm_apply hCne ((ey.subtypeRestr hCne).subtypeRestr_target_subset hVne hu1)
      change (ex.subtypeRestr hV'ne) (φ.symm (((ey.subtypeRestr hCne).subtypeRestr hVne).symm u)) =
        ex (ey.symm u)
      rw [OpenPartialHomeomorph.subtypeRestr_coe, Set.domRestrict_apply]
      change ex (((((ey.subtypeRestr hCne).subtypeRestr hVne).symm u : V) : C) : X) = ex (ey.symm u)
      rw [hval1, hval2]
  · have hsrc_empty : (c.symm ≫ₕ φ.toOpenPartialHomeomorph ≫ₕ c').source = ∅ := by
      ext v
      simp only [Set.mem_empty_iff_false, iff_false]
      intro _
      exact hV'ne ⟨c.symm v⟩
    have htgt_empty : (c.symm ≫ₕ φ.toOpenPartialHomeomorph ≫ₕ c').target = ∅ := by
      ext u
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hu
      exact hV'ne ⟨φ.symm (c'.symm u)⟩
    exact ⟨fun v hv => by rw [hsrc_empty] at hv; exact hv.elim,
      fun u hu => by rw [htgt_empty] at hu; exact hu.elim⟩

/-! #### Open stars of a global triangulation -/

/-- Uniqueness of the carrier simplex and positive barycentric weights in `gt.K`. -/
lemma gt_carrier_unique {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℝ) X] {emb : ProperPLEmbedding n X}
    (gt : GlobalTriangulation emb) {τ₁ τ₂ : Finset (ℕ →₀ ℝ)}
    (hτ₁ : τ₁ ∈ gt.K.faces) (hτ₂ : τ₂ ∈ gt.K.faces)
    {w₁ w₂ : (ℕ →₀ ℝ) → ℝ}
    (hw₁p : ∀ v ∈ τ₁, 0 < w₁ v) (hw₁s : ∑ v ∈ τ₁, w₁ v = 1)
    (hw₂p : ∀ v ∈ τ₂, 0 < w₂ v) (hw₂s : ∑ v ∈ τ₂, w₂ v = 1)
    (hsum : ∑ v ∈ τ₁, w₁ v • v = ∑ v ∈ τ₂, w₂ v • v) :
    τ₁ = τ₂ ∧ ∀ v ∈ τ₁, w₁ v = w₂ v := by
  classical
  have hy1 : ∑ v ∈ τ₁, w₁ v • v ∈ convexHull ℝ (τ₁ : Set (ℕ →₀ ℝ)) :=
    Finset.mem_convexHull'.mpr ⟨w₁, fun v hv => (hw₁p v hv).le, hw₁s, rfl⟩
  have hy2 : ∑ v ∈ τ₁, w₁ v • v ∈ convexHull ℝ (τ₂ : Set (ℕ →₀ ℝ)) :=
    Finset.mem_convexHull'.mpr ⟨w₂, fun v hv => (hw₂p v hv).le, hw₂s, hsum.symm⟩
  have hy12 : ∑ v ∈ τ₁, w₁ v • v ∈ convexHull ℝ ((τ₁ ∩ τ₂ : Finset (ℕ →₀ ℝ)) : Set (ℕ →₀ ℝ)) := by
    rw [Finset.coe_inter]
    exact gt.K.inter_subset_convexHull hτ₁ hτ₂ ⟨hy1, hy2⟩
  obtain ⟨w₃, hw₃nn, hw₃s, hw₃sum⟩ := Finset.mem_convexHull'.mp hy12
  have hsub12 : τ₁ ⊆ τ₂ := by
    let w3e : (ℕ →₀ ℝ) → ℝ := fun v => if v ∈ τ₁ ∩ τ₂ then w₃ v else 0
    have hw3e_s : ∑ v ∈ τ₁, w3e v = 1 := by
      have : ∑ v ∈ τ₁, w3e v = ∑ v ∈ τ₁ ∩ τ₂, w₃ v := by
        rw [← Finset.sum_subset Finset.inter_subset_left]
        · exact Finset.sum_congr rfl fun v hv => by dsimp only [w3e]; rw [if_pos hv]
        · intro v _ hv; dsimp only [w3e]; rw [if_neg hv]
      rw [this, hw₃s]
    have hw3e_sum : ∑ v ∈ τ₁, w3e v • v = ∑ v ∈ τ₁, w₁ v • v := by
      have : ∑ v ∈ τ₁, w3e v • v = ∑ v ∈ τ₁ ∩ τ₂, w₃ v • v := by
        rw [← Finset.sum_subset Finset.inter_subset_left]
        · exact Finset.sum_congr rfl fun v hv => by dsimp only [w3e]; rw [if_pos hv]
        · intro v _ hv; dsimp only [w3e]; rw [if_neg hv, zero_smul]
      rw [this, hw₃sum]
    have hind := (affineIndependent_iff_of_fintype ℝ (fun v : τ₁ => (v : ℕ →₀ ℝ))).mp (gt.K.indep hτ₁)
    have hdiff0 : ∑ v : τ₁, (w₁ v - w3e v) = 0 := by
      simp only [Finset.sum_sub_distrib]
      have h1 : ∑ v : τ₁, w₁ v = ∑ v ∈ τ₁, w₁ v := Finset.sum_attach τ₁ w₁
      have h2 : ∑ v : τ₁, w3e v = ∑ v ∈ τ₁, w3e v := Finset.sum_attach τ₁ w3e
      rw [h1, h2, hw₁s, hw3e_s, sub_self]
    have hdiff_vec : Finset.univ.weightedVSub (fun v : τ₁ => (v : ℕ →₀ ℝ)) (fun v => w₁ v - w3e v) = 0 := by
      rw [Finset.weightedVSub_eq_linear_combination (Finset.univ : Finset τ₁) hdiff0]
      simp only [sub_smul, Finset.sum_sub_distrib]
      have h1 : ∑ v : τ₁, w₁ v • (v : ℕ →₀ ℝ) = ∑ v ∈ τ₁, w₁ v • v :=
        Finset.sum_attach τ₁ (fun v => w₁ v • v)
      have h2 : ∑ v : τ₁, w3e v • (v : ℕ →₀ ℝ) = ∑ v ∈ τ₁, w3e v • v :=
        Finset.sum_attach τ₁ (fun v => w3e v • v)
      rw [h1, h2, hw3e_sum, sub_self]
    have heq := hind (fun v : τ₁ => w₁ v - w3e v) hdiff0 hdiff_vec
    intro v hv
    have hv0 : w₁ v - w3e v = 0 := heq ⟨v, hv⟩
    by_contra hv2
    have hnot : v ∉ τ₁ ∩ τ₂ := fun h => hv2 (Finset.mem_inter.mp h).2
    have : w3e v = 0 := if_neg hnot
    linarith [hw₁p v hv]
  have hsub21 : τ₂ ⊆ τ₁ := by
    let w3e : (ℕ →₀ ℝ) → ℝ := fun v => if v ∈ τ₁ ∩ τ₂ then w₃ v else 0
    have hw3e_s : ∑ v ∈ τ₂, w3e v = 1 := by
      have : ∑ v ∈ τ₂, w3e v = ∑ v ∈ τ₁ ∩ τ₂, w₃ v := by
        rw [← Finset.sum_subset Finset.inter_subset_right]
        · exact Finset.sum_congr rfl fun v hv => by dsimp only [w3e]; rw [if_pos hv]
        · intro v _ hv; dsimp only [w3e]; rw [if_neg hv]
      rw [this, hw₃s]
    have hw3e_sum : ∑ v ∈ τ₂, w3e v • v = ∑ v ∈ τ₂, w₂ v • v := by
      have : ∑ v ∈ τ₂, w3e v • v = ∑ v ∈ τ₁ ∩ τ₂, w₃ v • v := by
        rw [← Finset.sum_subset Finset.inter_subset_right]
        · exact Finset.sum_congr rfl fun v hv => by dsimp only [w3e]; rw [if_pos hv]
        · intro v _ hv; dsimp only [w3e]; rw [if_neg hv, zero_smul]
      rw [this, hw₃sum, hsum]
    have hind := (affineIndependent_iff_of_fintype ℝ (fun v : τ₂ => (v : ℕ →₀ ℝ))).mp (gt.K.indep hτ₂)
    have hdiff0 : ∑ v : τ₂, (w₂ v - w3e v) = 0 := by
      simp only [Finset.sum_sub_distrib]
      have h1 : ∑ v : τ₂, w₂ v = ∑ v ∈ τ₂, w₂ v := Finset.sum_attach τ₂ w₂
      have h2 : ∑ v : τ₂, w3e v = ∑ v ∈ τ₂, w3e v := Finset.sum_attach τ₂ w3e
      rw [h1, h2, hw₂s, hw3e_s, sub_self]
    have hdiff_vec : Finset.univ.weightedVSub (fun v : τ₂ => (v : ℕ →₀ ℝ)) (fun v => w₂ v - w3e v) = 0 := by
      rw [Finset.weightedVSub_eq_linear_combination (Finset.univ : Finset τ₂) hdiff0]
      simp only [sub_smul, Finset.sum_sub_distrib]
      have h1 : ∑ v : τ₂, w₂ v • (v : ℕ →₀ ℝ) = ∑ v ∈ τ₂, w₂ v • v :=
        Finset.sum_attach τ₂ (fun v => w₂ v • v)
      have h2 : ∑ v : τ₂, w3e v • (v : ℕ →₀ ℝ) = ∑ v ∈ τ₂, w3e v • v :=
        Finset.sum_attach τ₂ (fun v => w3e v • v)
      rw [h1, h2, hw3e_sum, sub_self]
    have heq := hind (fun v : τ₂ => w₂ v - w3e v) hdiff0 hdiff_vec
    intro v hv
    have hv0 : w₂ v - w3e v = 0 := heq ⟨v, hv⟩
    by_contra hv1
    have hnot : v ∉ τ₁ ∩ τ₂ := fun h => hv1 (Finset.mem_inter.mp h).1
    have : w3e v = 0 := if_neg hnot
    linarith [hw₂p v hv]
  have hτeq : τ₁ = τ₂ := Finset.Subset.antisymm hsub12 hsub21
  refine ⟨hτeq, ?_⟩
  subst hτeq
  have hind := (affineIndependent_iff_of_fintype ℝ (fun v : τ₁ => (v : ℕ →₀ ℝ))).mp (gt.K.indep hτ₁)
  have hdiff0 : ∑ v : τ₁, (w₁ v - w₂ v) = 0 := by
    simp only [Finset.sum_sub_distrib]
    have h1 : ∑ v : τ₁, w₁ v = ∑ v ∈ τ₁, w₁ v := Finset.sum_attach τ₁ w₁
    have h2 : ∑ v : τ₁, w₂ v = ∑ v ∈ τ₁, w₂ v := Finset.sum_attach τ₁ w₂
    rw [h1, h2, hw₁s, hw₂s, sub_self]
  have hdiff_vec : Finset.univ.weightedVSub (fun v : τ₁ => (v : ℕ →₀ ℝ)) (fun v => w₁ v - w₂ v) = 0 := by
    rw [Finset.weightedVSub_eq_linear_combination (Finset.univ : Finset τ₁) hdiff0]
    simp only [sub_smul, Finset.sum_sub_distrib]
    have h1 : ∑ v : τ₁, w₁ v • (v : ℕ →₀ ℝ) = ∑ v ∈ τ₁, w₁ v • v :=
      Finset.sum_attach τ₁ (fun v => w₁ v • v)
    have h2 : ∑ v : τ₁, w₂ v • (v : ℕ →₀ ℝ) = ∑ v ∈ τ₁, w₂ v • v :=
      Finset.sum_attach τ₁ (fun v => w₂ v • v)
    rw [h1, h2, hsum, sub_self]
  intro v hv
  have hv0 := hind (fun u : τ₁ => w₁ u - w₂ u) hdiff0 hdiff_vec ⟨v, hv⟩
  linarith

/-- Existence of a carrier simplex with strictly positive barycentric weights for any `x : X`. -/
lemma gt_carrier_exists {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℝ) X] {emb : ProperPLEmbedding n X}
    (gt : GlobalTriangulation emb) (x : X) :
    ∃ (τ : Finset (ℕ →₀ ℝ)) (w : (ℕ →₀ ℝ) → ℝ),
      τ ∈ gt.K.faces ∧ (∀ v ∈ τ, 0 < w v) ∧ ∑ v ∈ τ, w v = 1 ∧
      ∑ v ∈ τ, w v • v = emb.Φ x := by
  classical
  have hmem : emb.Φ x ∈ gt.K.space := gt.space_eq.symm ▸ ⟨x, rfl⟩
  obtain ⟨τ, hτ, hxτ⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hmem
  obtain ⟨w, hwnn, hws, hwsum⟩ := Finset.mem_convexHull'.mp hxτ
  let τ' := τ.filter (fun v => 0 < w v)
  have hsub : τ' ⊆ τ := Finset.filter_subset _ τ
  have hws' : ∑ v ∈ τ', w v = 1 := by
    rw [← hws]
    refine Finset.sum_subset hsub fun v hv hv' => ?_
    have hle : ¬ 0 < w v := fun hp => hv' (Finset.mem_filter.mpr ⟨hv, hp⟩)
    linarith [hwnn v hv]
  have hne' : τ'.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hws'
    exact zero_ne_one hws'
  have hwsum' : ∑ v ∈ τ', w v • v = emb.Φ x := by
    rw [← hwsum]
    refine Finset.sum_subset hsub fun v hv hv' => ?_
    have hle : ¬ 0 < w v := fun hp => hv' (Finset.mem_filter.mpr ⟨hv, hp⟩)
    have h0 : w v = 0 := le_antisymm (not_lt.mp hle) (hwnn v hv)
    rw [h0, zero_smul]
  exact ⟨τ', w, (gt.K.isRelLowerSet_faces hτ).2 hsub hne',
    fun v hv => (Finset.mem_filter.mp hv).2, hws', hwsum'⟩

/-- Open star of a vertex `v` in `gt`. -/
def openStarVertex {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℝ) X] {emb : ProperPLEmbedding n X}
    (gt : GlobalTriangulation emb) (v : ℕ →₀ ℝ) : Set X :=
  {x : X | ∃ (τ : Finset (ℕ →₀ ℝ)) (w : (ℕ →₀ ℝ) → ℝ),
    τ ∈ gt.K.faces ∧ v ∈ τ ∧ (∀ u ∈ τ, 0 < w u) ∧ ∑ u ∈ τ, w u = 1 ∧
    ∑ u ∈ τ, w u • u = emb.Φ x}

/-- Open star of a nonempty finite set of vertices `s` in `gt`. -/
def openStarSimplex {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℝ) X] {emb : ProperPLEmbedding n X}
    (gt : GlobalTriangulation emb) (s : Finset (ℕ →₀ ℝ)) : Set X :=
  {x : X | ∃ (τ : Finset (ℕ →₀ ℝ)) (w : (ℕ →₀ ℝ) → ℝ),
    τ ∈ gt.K.faces ∧ s ⊆ τ ∧ (∀ u ∈ τ, 0 < w u) ∧ ∑ u ∈ τ, w u = 1 ∧
    ∑ u ∈ τ, w u • u = emb.Φ x}

lemma openStarSimplex_eq_biInter {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℝ) X] {emb : ProperPLEmbedding n X}
    (gt : GlobalTriangulation emb) {s : Finset (ℕ →₀ ℝ)} (hs : s.Nonempty) :
    openStarSimplex gt s = ⋂ v ∈ s, openStarVertex gt v := by
  ext x
  simp only [openStarSimplex, openStarVertex, Set.mem_ofPred_eq, Set.mem_iInter]
  constructor
  · rintro ⟨τ, w, hτ, hsτ, hwp, hws, hwsum⟩ v hv
    exact ⟨τ, w, hτ, hsτ hv, hwp, hws, hwsum⟩
  · intro h
    obtain ⟨v₀, hv₀⟩ := hs
    obtain ⟨τ₀, w₀, hτ₀, _, hw₀p, hw₀s, hw₀sum⟩ := h v₀ hv₀
    refine ⟨τ₀, w₀, hτ₀, fun v hv => ?_, hw₀p, hw₀s, hw₀sum⟩
    obtain ⟨τ, w, hτ, hvτ, hwp, hws, hwsum⟩ := h v hv
    have hτeq := (gt_carrier_unique gt hτ hτ₀ hwp hws hw₀p hw₀s (hwsum.trans hw₀sum.symm)).1
    exact hτeq ▸ hvτ

lemma openStarSimplex_eq_empty_of_notMem {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℝ) X] {emb : ProperPLEmbedding n X}
    (gt : GlobalTriangulation emb) {s : Finset (ℕ →₀ ℝ)} (hs : s.Nonempty)
    (hnot : s ∉ gt.K.faces) : openStarSimplex gt s = ∅ := by
  ext x
  simp only [openStarSimplex, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨τ, _, hτ, hsτ, _, _, _⟩
  exact hnot ((gt.K.isRelLowerSet_faces hτ).2 hsτ hs)

/-- Every vertex of a face in `gt.sliceFaces m` vanishes at coordinates `≥ emb.sliceDim m`. -/
lemma gt_slice_vanish {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℝ) X] {emb : ProperPLEmbedding n X}
    (gt : GlobalTriangulation emb) {m : ℕ} {τ : Finset (ℕ →₀ ℝ)} (hτ : τ ∈ gt.sliceFaces m)
    {v : ℕ →₀ ℝ} (hv : v ∈ τ) :
    ∀ t, emb.sliceDim m ≤ t → v t = 0 := by
  have hv_mem : v ∈ gt.K.space := by
    refine Geometry.SimplicialComplex.mem_space_iff.mpr ⟨τ, ?_, subset_convexHull ℝ _ hv⟩
    rw [gt.faces_eq]; exact Set.mem_iUnion.mpr ⟨m, hτ⟩
  rw [gt.space_eq] at hv_mem
  obtain ⟨x, rfl⟩ := hv_mem
  exact emb.slice_vanish m x (gt.slice_bounds m τ hτ _ hv).2

lemma isOpen_openStarVertex {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℝ) X] {emb : ProperPLEmbedding n X}
    (gt : GlobalTriangulation emb) (v : ℕ →₀ ℝ) :
    IsOpen (openStarVertex gt v) := by
  classical
  rw [isOpen_iff_mem_nhds]
  intro x hx
  let M : ℕ := Nat.floor (emb.Φ x 0) + 1
  have hxlt : emb.Φ x 0 < (M : ℝ) := by
    dsimp only [M]; push_cast; exact Nat.lt_floor_add_one (emb.Φ x 0)
  let D : ℕ := emb.sliceDim M
  let π : (ℕ →₀ ℝ) →ₗ[ℝ] (Fin D → ℝ) :=
    { toFun := fun z i => z i.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hπ_cont : Continuous (fun y : X => π (emb.Φ y)) :=
    continuous_pi fun i => (emb.coord_pl i.val).1
  let Avoid : Finset (Finset (ℕ →₀ ℝ)) :=
    (Finset.range M).biUnion fun m => (gt.sliceFaces m).filter (fun τ => v ∉ τ)
  let Kavoid : Set (Fin D → ℝ) :=
    ⋃ τ ∈ Avoid, convexHull ℝ ((τ.image π : Finset (Fin D → ℝ)) : Set (Fin D → ℝ))
  have hKclosed : IsClosed Kavoid :=
    Avoid.finite_toSet.isClosed_biUnion fun τ _ =>
      Set.Finite.isClosed_convexHull (𝕜 := ℝ) (τ.image π).finite_toSet
  have hx_not : π (emb.Φ x) ∉ Kavoid := by
    intro hmem
    obtain ⟨τ, hτAv, hπx⟩ := Set.mem_iUnion₂.mp hmem
    obtain ⟨m, hm, hτf⟩ := Finset.mem_biUnion.mp hτAv
    have hmM : m < M := Finset.mem_range.mp hm
    have hτm : τ ∈ gt.sliceFaces m := (Finset.mem_filter.mp hτf).1
    have hvnot : v ∉ τ := (Finset.mem_filter.mp hτf).2
    -- Pull back the convex combination along π
    have hπ_hull : ∃ w' : (ℕ →₀ ℝ) → ℝ, (∀ u ∈ τ, 0 ≤ w' u) ∧ ∑ u ∈ τ, w' u = 1 ∧
        π (∑ u ∈ τ, w' u • u) = π (emb.Φ x) := by
      have hx_im : π (emb.Φ x) ∈ π '' convexHull ℝ (τ : Set (ℕ →₀ ℝ)) := by
        rw [LinearMap.image_convexHull π]
        have : π '' (τ : Set (ℕ →₀ ℝ)) = ((τ.image π : Finset (Fin D → ℝ)) : Set (Fin D → ℝ)) := by
          ext z; simp
        rwa [this]
      obtain ⟨z, hz, hπz⟩ := hx_im
      obtain ⟨w', hw'nn, hw's, hw'sum⟩ := Finset.mem_convexHull'.mp hz
      exact ⟨w', hw'nn, hw's, by rw [hw'sum, hπz]⟩
    obtain ⟨w', hw'nn, hw's, hw'π⟩ := hπ_hull
    have hdim_le : emb.sliceDim m ≤ D := emb.sliceDim_mono hmM.le
    have hx_van : ∀ t, D ≤ t → emb.Φ x t = 0 :=
      emb.slice_vanish M x (by linarith)
    have hsum_van : ∀ t, D ≤ t → (∑ u ∈ τ, w' u • u) t = 0 := by
      intro t ht
      rw [Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun u hu => ?_
      rw [Finsupp.smul_apply, smul_eq_mul, gt_slice_vanish gt hτm hu t (le_trans hdim_le ht), mul_zero]
    have hsum_eq : ∑ u ∈ τ, w' u • u = emb.Φ x := by
      ext t
      by_cases ht : t < D
      · exact congr_fun hw'π ⟨t, ht⟩
      · rw [hsum_van t (not_lt.mp ht), hx_van t (not_lt.mp ht)]
    have hx_in_τ : emb.Φ x ∈ convexHull ℝ (τ : Set (ℕ →₀ ℝ)) :=
      Finset.mem_convexHull'.mpr ⟨w', hw'nn, hw's, hsum_eq⟩
    -- Filter w' to positive support to compare with x's carrier
    let τ' := τ.filter (fun u => 0 < w' u)
    have hsub' : τ' ⊆ τ := Finset.filter_subset _ τ
    have hws' : ∑ u ∈ τ', w' u = 1 := by
      rw [← hw's]
      refine Finset.sum_subset hsub' fun u hu hu' => ?_
      have : ¬ 0 < w' u := fun hp => hu' (Finset.mem_filter.mpr ⟨hu, hp⟩)
      linarith [hw'nn u hu]
    have hne' : τ'.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hws'
      exact zero_ne_one hws'
    have hsum' : ∑ u ∈ τ', w' u • u = emb.Φ x := by
      rw [← hsum_eq]
      refine Finset.sum_subset hsub' fun u hu hu' => ?_
      have : ¬ 0 < w' u := fun hp => hu' (Finset.mem_filter.mpr ⟨hu, hp⟩)
      have h0 : w' u = 0 := le_antisymm (not_lt.mp this) (hw'nn u hu)
      rw [h0, zero_smul]
    have hτ_face : τ ∈ gt.K.faces := by rw [gt.faces_eq]; exact Set.mem_iUnion.mpr ⟨m, hτm⟩
    have hτ'_face : τ' ∈ gt.K.faces := (gt.K.isRelLowerSet_faces hτ_face).2 hsub' hne'
    obtain ⟨τ₀, w₀, hτ₀, hvτ₀, hw₀p, hw₀s, hw₀sum⟩ := hx
    have hτeq := (gt_carrier_unique gt hτ₀ hτ'_face hw₀p hw₀s
      (fun u hu => (Finset.mem_filter.mp hu).2) hws' (hw₀sum.trans hsum'.symm)).1
    exact hvnot (hsub' (hτeq ▸ hvτ₀))
  let U : Set X := {y : X | emb.Φ y 0 < (M : ℝ)} ∩ (fun y => π (emb.Φ y)) ⁻¹' Kavoidᶜ
  have hUopen : IsOpen U :=
    (isOpen_lt (emb.coord_pl 0).1 continuous_const).inter (hKclosed.isOpen_compl.preimage hπ_cont)
  have hxU : x ∈ U := ⟨hxlt, hx_not⟩
  refine Filter.mem_of_superset (hUopen.mem_nhds hxU) fun y hy => ?_
  obtain ⟨τ, w, hτ, hwp, hws, hwsum⟩ := gt_carrier_exists gt y
  have hτin : ∃ m, τ ∈ gt.sliceFaces m := by
    rw [gt.faces_eq] at hτ; exact Set.mem_iUnion.mp hτ
  obtain ⟨m, hτm⟩ := hτin
  have hm_lt : m < M := by
    have hle : (m : ℝ) ≤ emb.Φ y 0 := by
      rw [← hwsum, Finsupp.finsetSum_apply]
      calc (m : ℝ) = ∑ u ∈ τ, w u * (m : ℝ) := by rw [← Finset.sum_mul, hws, one_mul]
        _ ≤ ∑ u ∈ τ, w u * u 0 := Finset.sum_le_sum fun u hu =>
            mul_le_mul_of_nonneg_left (gt.slice_bounds m τ hτm u hu).1 (hwp u hu).le
        _ = ∑ u ∈ τ, (w u • u) 0 := Finset.sum_congr rfl fun u _ => by rw [Finsupp.smul_apply, smul_eq_mul]
    exact Nat.cast_lt.mp (lt_of_le_of_lt hle hy.1)
  by_contra hvnot_y
  have hvnot : v ∉ τ := fun hvτ => hvnot_y ⟨τ, w, hτ, hvτ, hwp, hws, hwsum⟩
  have hτAv : τ ∈ Avoid :=
    Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr hm_lt, Finset.mem_filter.mpr ⟨hτm, hvnot⟩⟩
  apply hy.2
  refine Set.mem_iUnion₂.mpr ⟨τ, hτAv, ?_⟩
  have : π (emb.Φ y) ∈ π '' convexHull ℝ (τ : Set (ℕ →₀ ℝ)) :=
    ⟨emb.Φ y, Finset.mem_convexHull'.mpr ⟨w, fun u hu => (hwp u hu).le, hws, hwsum⟩, rfl⟩
  rw [LinearMap.image_convexHull π] at this
  have him : π '' (τ : Set (ℕ →₀ ℝ)) = ((τ.image π : Finset (Fin D → ℝ)) : Set (Fin D → ℝ)) := by
    ext z; simp
  rwa [← him]

lemma iUnion_openStarVertex {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℝ) X] {emb : ProperPLEmbedding n X}
    (gt : GlobalTriangulation emb) :
    (⋃ v : {v : ℕ →₀ ℝ // {v} ∈ gt.K.faces}, openStarVertex gt v.1) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨τ, w, hτ, hwp, hws, hwsum⟩ := gt_carrier_exists gt x
  obtain ⟨v, hv⟩ := (gt.K.isRelLowerSet_faces hτ).1
  have hv_face : {v} ∈ gt.K.faces :=
    (gt.K.isRelLowerSet_faces hτ).2 (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  exact ⟨⟨v, hv_face⟩, τ, w, hτ, hv, hwp, hws, hwsum⟩

lemma locallyFinite_openStarVertex {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℝ) X] {emb : ProperPLEmbedding n X}
    (gt : GlobalTriangulation emb) :
    LocallyFinite (fun v : {v : ℕ →₀ ℝ // {v} ∈ gt.K.faces} => openStarVertex gt v.1) := by
  classical
  intro x
  let M : ℕ := Nat.floor (emb.Φ x 0) + 1
  have hxlt : emb.Φ x 0 < (M : ℝ) := by
    dsimp only [M]; push_cast; exact Nat.lt_floor_add_one (emb.Φ x 0)
  let U : Set X := {y : X | emb.Φ y 0 < (M : ℝ)}
  refine ⟨U, (isOpen_lt (emb.coord_pl 0).1 continuous_const).mem_nhds hxlt, ?_⟩
  let Vfin : Finset (ℕ →₀ ℝ) :=
    (Finset.range M).biUnion fun m => (gt.sliceFaces m).biUnion id
  have hsub : {v : {v : ℕ →₀ ℝ // {v} ∈ gt.K.faces} | (openStarVertex gt v.1 ∩ U).Nonempty} ⊆
      Subtype.val ⁻¹' (Vfin : Set (ℕ →₀ ℝ)) := by
    rintro v ⟨y, ⟨τ, w, hτ, hvτ, hwp, hws, hwsum⟩, hyU⟩
    have hτin : ∃ m, τ ∈ gt.sliceFaces m := by
      rw [gt.faces_eq] at hτ; exact Set.mem_iUnion.mp hτ
    obtain ⟨m, hτm⟩ := hτin
    have hm_lt : m < M := by
      have hle : (m : ℝ) ≤ emb.Φ y 0 := by
        rw [← hwsum, Finsupp.finsetSum_apply]
        calc (m : ℝ) = ∑ u ∈ τ, w u * (m : ℝ) := by rw [← Finset.sum_mul, hws, one_mul]
          _ ≤ ∑ u ∈ τ, w u * u 0 := Finset.sum_le_sum fun u hu =>
              mul_le_mul_of_nonneg_left (gt.slice_bounds m τ hτm u hu).1 (hwp u hu).le
          _ = ∑ u ∈ τ, (w u • u) 0 := Finset.sum_congr rfl fun u _ => by rw [Finsupp.smul_apply, smul_eq_mul]
      exact Nat.cast_lt.mp (lt_of_le_of_lt hle hyU)
    exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr hm_lt,
      Finset.mem_biUnion.mpr ⟨τ, hτm, hvτ⟩⟩
  exact (Vfin.finite_toSet.preimage Subtype.val_injective.injOn).subset hsub

/-! #### Simplicial cone inequalities and matching barycentric triangulation -/

/-- A linearly independent family `w : ι → E` (`Fintype ι`) admits a linear left inverse
`g : E →ₗ[ℝ] (ι → ℝ)` characterizing membership in the simplicial cone `{∑ c i • w i | c ≥ 0}`. -/
lemma simplicial_cone_exists_leftInverse {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup E] [Module ℝ E] {w : ι → E} (hw : LinearIndependent ℝ w) :
    ∃ g : E →ₗ[ℝ] (ι → ℝ),
      (∀ c : ι → ℝ, g (∑ i, c i • w i) = c) ∧
      (∀ u : E, (∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i, c i • w i = u) ↔
        (∑ i, g u i • w i = u) ∧ ∀ i, 0 ≤ g u i) := by
  let T : (ι → ℝ) →ₗ[ℝ] E :=
    { toFun := fun c => ∑ i, c i • w i
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hker : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    have h0 : ∑ i : ι, c i • w i = 0 := hc
    exact funext fun i => (Fintype.linearIndependent_iff.mp hw) c h0 i
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective T hker
  have hgT : ∀ c : ι → ℝ, g (∑ i, c i • w i) = c := fun c =>
    congr_fun (congr_arg DFunLike.coe hg) c
  refine ⟨g, hgT, fun u => ⟨?_, ?_⟩⟩
  · rintro ⟨c, hc, rfl⟩
    rw [hgT c]
    exact ⟨rfl, hc⟩
  · rintro ⟨hTu, hgu⟩
    exact ⟨g u, hgu, hTu⟩

/-- Matching barycentric cone triangulation of `ℝ^n` (around `0`) and `openStarSimplex gt τ₀`
(around the barycenter `p` of `τ₀`), indexed by the same finite set of sign chains. -/
structure MatchingConeTriangulation {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℝ) X] {emb : ProperPLEmbedding n X}
    (gt : GlobalTriangulation emb) (τ₀ : Finset (ℕ →₀ ℝ)) where
  M : ℕ
  M0 : ℕ
  D : ℕ
  D_eq : D = emb.sliceDim M0
  star_sub_sublevel : ∀ x ∈ openStarSimplex gt τ₀, emb.Φ x 0 ≤ (M0 : ℝ) + 1
  p : ℕ →₀ ℝ
  x0 : X
  x0_mem : x0 ∈ openStarSimplex gt τ₀
  Φ_x0 : emb.Φ x0 = p
  p_vanish : ∀ t, D ≤ t → p t = 0
  valid : Finset (Fin M → Ordering)
  chains : Finset (Finset (Fin M → Ordering))
  q : (Fin M → Ordering) → (Fin n → ℝ)
  v : (Fin M → Ordering) → (ℕ →₀ ℝ)
  v_vanish : ∀ σ ∈ valid, ∀ t, D ≤ t → v σ t = 0
  chains_spec : ∀ C ∈ chains, C.Nonempty ∧ IsSignChain C ∧ ∀ σ ∈ C, σ ∈ valid
  chains_down : ∀ C ∈ chains, ∀ C' ⊆ C, C'.Nonempty → C' ∈ chains
  q_linIndep : ∀ C ∈ chains, LinearIndependent ℝ (fun σ : C => q σ)
  v_linIndep : ∀ C ∈ chains, LinearIndependent ℝ (fun σ : C => v σ - p)
  q_norm_sum : ∀ C ∈ chains, ∀ x : (Fin M → Ordering) → ℝ, (∀ σ ∈ C, 0 ≤ x σ) →
    ‖∑ σ ∈ C, x σ • q σ‖ = ∑ σ ∈ C, x σ
  rn_cover : ∀ u : Fin n → ℝ, u ≠ 0 → ∃ C ∈ chains, ∃ x : (Fin M → Ordering) → ℝ,
    (∀ σ ∈ C, 0 < x σ) ∧ ∑ σ ∈ C, x σ • q σ = u
  rn_unique : ∀ C₁ ∈ chains, ∀ C₂ ∈ chains, ∀ x₁ x₂ : (Fin M → Ordering) → ℝ,
    (∀ σ ∈ C₁, 0 < x₁ σ) → (∀ σ ∈ C₂, 0 < x₂ σ) →
    ∑ σ ∈ C₁, x₁ σ • q σ = ∑ σ ∈ C₂, x₂ σ • q σ →
    C₁ = C₂ ∧ ∀ σ ∈ C₁, x₁ σ = x₂ σ
  star_mem_of_combo : ∀ C ∈ chains, ∀ y : (Fin M → Ordering) → ℝ,
    (∀ σ ∈ C, 0 ≤ y σ) → ∑ σ ∈ C, y σ < 1 →
    p + ∑ σ ∈ C, y σ • (v σ - p) ∈ emb.Φ '' openStarSimplex gt τ₀
  star_notMem_of_sum_one : ∀ C ∈ chains, ∀ y : (Fin M → Ordering) → ℝ,
    (∀ σ ∈ C, 0 ≤ y σ) → ∑ σ ∈ C, y σ = 1 →
    p + ∑ σ ∈ C, y σ • (v σ - p) ∉ emb.Φ '' openStarSimplex gt τ₀
  star_cover : ∀ z ∈ emb.Φ '' openStarSimplex gt τ₀, z ≠ p →
    ∃ C ∈ chains, ∃ y : (Fin M → Ordering) → ℝ,
      (∀ σ ∈ C, 0 < y σ) ∧ ∑ σ ∈ C, y σ < 1 ∧ p + ∑ σ ∈ C, y σ • (v σ - p) = z
  star_unique : ∀ C₁ ∈ chains, ∀ C₂ ∈ chains, ∀ y₁ y₂ : (Fin M → Ordering) → ℝ,
    (∀ σ ∈ C₁, 0 < y₁ σ) → ∑ σ ∈ C₁, y₁ σ < 1 →
    (∀ σ ∈ C₂, 0 < y₂ σ) → ∑ σ ∈ C₂, y₂ σ < 1 →
    ∑ σ ∈ C₁, y₁ σ • (v σ - p) = ∑ σ ∈ C₂, y₂ σ • (v σ - p) →
    C₁ = C₂ ∧ ∀ σ ∈ C₁, y₁ σ = y₂ σ

/-- Cone and ray geometry of `openStarSimplex gt τ₀` around the barycenter `p` of `τ₀`. -/
structure StarConeData {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℝ) X] {emb : ProperPLEmbedding n X}
    (gt : GlobalTriangulation emb) (τ₀ : Finset (ℕ →₀ ℝ)) where
  M0 : ℕ
  D : ℕ
  D_eq : D = emb.sliceDim M0
  star_sub_sublevel : ∀ x ∈ openStarSimplex gt τ₀, emb.Φ x 0 ≤ (M0 : ℝ) + 1
  p : ℕ →₀ ℝ
  x0 : X
  x0_mem : x0 ∈ openStarSimplex gt τ₀
  Φ_x0 : emb.Φ x0 = p
  p_vanish : ∀ t, D ≤ t → p t = 0
  linkBdryFaces : Finset (Finset (ℕ →₀ ℝ))
  Lset : Set (ℕ →₀ ℝ)
  Lset_eq : Lset = ⋃ τ' ∈ linkBdryFaces, convexHull ℝ (τ' : Set (ℕ →₀ ℝ))
  Lset_vanish : ∀ y ∈ Lset, ∀ t, D ≤ t → y t = 0
  Lset_not_star : ∀ y ∈ Lset, y ∉ emb.Φ '' openStarSimplex gt τ₀
  cone_mem : ∀ y ∈ Lset, ∀ s ∈ Set.Icc (0 : ℝ) 1,
    ((1 - s) • p + s • y) ∈ gt.K.space ∧
    (((1 - s) • p + s • y) ∈ emb.Φ '' openStarSimplex gt τ₀ ↔ s < 1)
  cone_exists : ∀ z ∈ emb.Φ '' openStarSimplex gt τ₀, z ≠ p →
    ∃ s ∈ Set.Ioo (0 : ℝ) 1, ∃ y ∈ Lset, (1 - s) • p + s • y = z
  L0 : (ℕ →₀ ℝ) →ᵃ[ℝ] (Fin n → ℝ)
  L0_lin : ∀ z, L0.linear (z - p) = L0 z
  L0_ne_zero : ∀ y ∈ Lset, L0 y ≠ 0
  ray_uniq : ∀ y₁ ∈ Lset, ∀ y₂ ∈ Lset, ∀ t₁ t₂ : ℝ, 0 < t₁ → 0 < t₂ →
    t₁ • L0 y₁ = t₂ • L0 y₂ → t₁ = t₂ ∧ y₁ = y₂
  rayScale : (Fin n → ℝ) → ℝ
  rayPoint : (Fin n → ℝ) → (ℕ →₀ ℝ)
  ray_spec : ∀ u : Fin n → ℝ, u ≠ 0 →
    0 < rayScale u ∧ rayPoint u ∈ Lset ∧ rayScale u • L0 (rayPoint u) = u
  L0_linIndep : ∀ τ' ∈ linkBdryFaces, LinearIndependent ℝ (fun v : τ' => L0 (v : ℕ →₀ ℝ))

lemma exists_starConeData {n : ℕ} {X : Type*} [TopologicalSpace X]
    [T2Space X] [ChartedSpace (Fin n → ℝ) X] {emb : ProperPLEmbedding n X}
    (gt : GlobalTriangulation emb) {τ₀ : Finset (ℕ →₀ ℝ)} (hτ₀ : τ₀ ∈ gt.K.faces) :
    Nonempty (StarConeData gt τ₀) := by
  classical
  have hτ₀_ne : τ₀.Nonempty := (gt.K.isRelLowerSet_faces hτ₀).1
  have hτ₀_card_pos : (0 : ℝ) < (τ₀.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hτ₀_ne)
  obtain ⟨m₀, hm₀⟩ := Set.mem_iUnion.mp (gt.faces_eq ▸ hτ₀)
  let M0 : ℕ := m₀ + 1
  let D : ℕ := emb.sliceDim M0
  let π : (ℕ →₀ ℝ) →ₗ[ℝ] (Fin D → ℝ) :=
    { toFun := fun z i => z i.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- Every face containing τ₀ lies in gt.sliceFaces m for some m ≤ M0
  have hstar_slice : ∀ τ ∈ gt.K.faces, τ₀ ⊆ τ → ∃ m ≤ M0, τ ∈ gt.sliceFaces m := by
    intro τ hτ hsub
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (gt.faces_eq ▸ hτ)
    obtain ⟨v₀, hv₀⟩ := hτ₀_ne
    have h1 : (m : ℝ) ≤ v₀ 0 := (gt.slice_bounds m τ hm v₀ (hsub hv₀)).1
    have h2 : v₀ 0 ≤ (m₀ : ℝ) + 1 := (gt.slice_bounds m₀ τ₀ hm₀ v₀ hv₀).2
    have hmle : m ≤ M0 := by
      have : (m : ℝ) ≤ (M0 : ℝ) := by dsimp only [M0]; push_cast; linarith
      exact Nat.cast_le.mp this
    exact ⟨m, hmle, hm⟩
  -- Barycenter p of τ₀ and corresponding x0 ∈ openStarSimplex gt τ₀
  let p : ℕ →₀ ℝ := (τ₀.card : ℝ)⁻¹ • ∑ v ∈ τ₀, v
  have hp_sum_eq : ∑ v ∈ τ₀, ((τ₀.card : ℝ)⁻¹) • v = p := by
    dsimp only [p]; rw [Finset.smul_sum]
  have hp_wsum : ∑ _v ∈ τ₀, (τ₀.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hτ₀_card_pos)]
  have hp_space : p ∈ gt.K.space :=
    Geometry.SimplicialComplex.mem_space_iff.mpr ⟨τ₀, hτ₀,
      Finset.mem_convexHull'.mpr ⟨fun _ => (τ₀.card : ℝ)⁻¹,
        fun _ _ => inv_nonneg.mpr hτ₀_card_pos.le, hp_wsum, hp_sum_eq⟩⟩
  obtain ⟨x0, hx0_eq⟩ := gt.space_eq ▸ hp_space
  have hx0_mem : x0 ∈ openStarSimplex gt τ₀ :=
    ⟨τ₀, fun _ => (τ₀.card : ℝ)⁻¹, hτ₀, Finset.Subset.refl _,
      fun _ _ => inv_pos.mpr hτ₀_card_pos, hp_wsum, hp_sum_eq.trans hx0_eq.symm⟩
  -- Star faces and link boundary faces
  let starFaces : Finset (Finset (ℕ →₀ ℝ)) :=
    ((Finset.range (M0 + 1)).biUnion gt.sliceFaces).filter (fun τ => τ₀ ⊆ τ)
  have hstar_iff : ∀ τ, τ ∈ starFaces ↔ τ ∈ gt.K.faces ∧ τ₀ ⊆ τ := by
    intro τ
    simp only [starFaces, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨⟨m, _, hm⟩, hsub⟩
      exact ⟨gt.faces_eq.symm ▸ Set.mem_iUnion.mpr ⟨m, hm⟩, hsub⟩
    · rintro ⟨hτ, hsub⟩
      obtain ⟨m, hmle, hm⟩ := hstar_slice τ hτ hsub
      exact ⟨⟨m, Nat.lt_succ_of_le hmle, hm⟩, hsub⟩
  have hstar_sublevel : ∀ x ∈ openStarSimplex gt τ₀, emb.Φ x 0 ≤ (M0 : ℝ) + 1 := by
    rintro x ⟨τ, w, hτ, hsub, hwp, hws, hwsum⟩
    obtain ⟨m, hmle, hm⟩ := hstar_slice τ hτ hsub
    rw [← hwsum, Finsupp.finsetSum_apply]
    calc ∑ u ∈ τ, (w u • u) 0 = ∑ u ∈ τ, w u * u 0 :=
          Finset.sum_congr rfl fun u _ => by rw [Finsupp.smul_apply, smul_eq_mul]
      _ ≤ ∑ u ∈ τ, w u * ((m : ℝ) + 1) := Finset.sum_le_sum fun u hu =>
          mul_le_mul_of_nonneg_left (gt.slice_bounds m τ hm u hu).2 (hwp u hu).le
      _ = (m : ℝ) + 1 := by rw [← Finset.sum_mul, hws, one_mul]
      _ ≤ (M0 : ℝ) + 1 := by gcongr
  have hp_vanish : ∀ t, D ≤ t → p t = 0 := by
    rw [← hx0_eq]
    exact emb.slice_vanish M0 x0 (hstar_sublevel x0 hx0_mem)
  let linkBdryFaces : Finset (Finset (ℕ →₀ ℝ)) :=
    starFaces.biUnion fun τ => τ.powerset.filter (fun τ' => τ'.Nonempty ∧ ¬ τ₀ ⊆ τ')
  have hlink_iff : ∀ τ', τ' ∈ linkBdryFaces ↔
      τ'.Nonempty ∧ ¬ τ₀ ⊆ τ' ∧ ∃ τ ∈ starFaces, τ' ⊆ τ := by
    intro τ'
    simp only [linkBdryFaces, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨τ, hτ, hsub, hne, hnot⟩; exact ⟨hne, hnot, τ, hτ, hsub⟩
    · rintro ⟨hne, hnot, τ, hτ, hsub⟩; exact ⟨τ, hτ, hsub, hne, hnot⟩
  have hlink_face : ∀ τ' ∈ linkBdryFaces, τ' ∈ gt.K.faces := by
    intro τ' hτ'
    obtain ⟨hne, _, τ, hτ, hsub⟩ := (hlink_iff τ').mp hτ'
    exact (gt.K.isRelLowerSet_faces ((hstar_iff τ).mp hτ).1).2 hsub hne
  let Lset : Set (ℕ →₀ ℝ) := ⋃ τ' ∈ linkBdryFaces, convexHull ℝ (τ' : Set (ℕ →₀ ℝ))
  have hLset_vanish : ∀ y ∈ Lset, ∀ t, D ≤ t → y t = 0 := by
    intro y hy t ht
    obtain ⟨τ', hτ', hyτ'⟩ := Set.mem_iUnion₂.mp hy
    obtain ⟨_, _, τ, hτ, hsub⟩ := (hlink_iff τ').mp hτ'
    obtain ⟨m, hmle, hm⟩ := hstar_slice τ ((hstar_iff τ).mp hτ).1 ((hstar_iff τ).mp hτ).2
    obtain ⟨w, _, _, hwsum⟩ := Finset.mem_convexHull'.mp hyτ'
    rw [← hwsum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [Finsupp.smul_apply, smul_eq_mul,
      gt_slice_vanish gt hm (hsub hu) t (le_trans (emb.sliceDim_mono hmle) ht), mul_zero]
  have hLset_sublevel : ∀ y ∈ Lset, ∃ x : X, emb.Φ x = y ∧ emb.Φ x 0 ≤ (M0 : ℝ) + 1 := by
    intro y hy
    obtain ⟨τ', hτ', hyτ'⟩ := Set.mem_iUnion₂.mp hy
    obtain ⟨_, _, τ, hτ, hsub⟩ := (hlink_iff τ').mp hτ'
    obtain ⟨m, hmle, hm⟩ := hstar_slice τ ((hstar_iff τ).mp hτ).1 ((hstar_iff τ).mp hτ).2
    have hysp : y ∈ gt.K.space :=
      Geometry.SimplicialComplex.mem_space_iff.mpr ⟨τ', hlink_face τ' hτ', hyτ'⟩
    obtain ⟨x, hx⟩ := gt.space_eq ▸ hysp
    obtain ⟨w, hwnn, hws, hwsum⟩ := Finset.mem_convexHull'.mp hyτ'
    refine ⟨x, hx, ?_⟩
    rw [hx, ← hwsum, Finsupp.finsetSum_apply]
    calc ∑ u ∈ τ', (w u • u) 0 = ∑ u ∈ τ', w u * u 0 :=
          Finset.sum_congr rfl fun u _ => by rw [Finsupp.smul_apply, smul_eq_mul]
      _ ≤ ∑ u ∈ τ', w u * ((m : ℝ) + 1) := Finset.sum_le_sum fun u hu =>
          mul_le_mul_of_nonneg_left (gt.slice_bounds m τ hm u (hsub hu)).2 (hwnn u hu)
      _ = (m : ℝ) + 1 := by rw [← Finset.sum_mul, hws, one_mul]
      _ ≤ (M0 : ℝ) + 1 := by gcongr
  have hLset_not_star : ∀ y ∈ Lset, y ∉ emb.Φ '' openStarSimplex gt τ₀ := by
    intro y hy ⟨x, ⟨τ, w, hτ, hsub, hwp, hws, hwsum⟩, hxy⟩
    obtain ⟨τ', hτ', hyτ'⟩ := Set.mem_iUnion₂.mp hy
    obtain ⟨_, hnot, _, _, _⟩ := (hlink_iff τ').mp hτ'
    obtain ⟨w', hw'nn, hw's, hw'sum⟩ := Finset.mem_convexHull'.mp hyτ'
    let τ'' := τ'.filter (fun u => 0 < w' u)
    have hsub'' : τ'' ⊆ τ' := Finset.filter_subset _ τ'
    have hws'' : ∑ u ∈ τ'', w' u = 1 := by
      rw [← hw's]
      refine Finset.sum_subset hsub'' fun u hu hu' => ?_
      have : ¬ 0 < w' u := fun hp => hu' (Finset.mem_filter.mpr ⟨hu, hp⟩)
      linarith [hw'nn u hu]
    have hne'' : τ''.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hws''
      exact zero_ne_one hws''
    have hwsum'' : ∑ u ∈ τ'', w' u • u = y := by
      rw [← hw'sum]
      refine Finset.sum_subset hsub'' fun u hu hu' => ?_
      have : ¬ 0 < w' u := fun hp => hu' (Finset.mem_filter.mpr ⟨hu, hp⟩)
      have h0 : w' u = 0 := le_antisymm (not_lt.mp this) (hw'nn u hu)
      rw [h0, zero_smul]
    have hτ''_face : τ'' ∈ gt.K.faces := (gt.K.isRelLowerSet_faces (hlink_face τ' hτ')).2 hsub'' hne''
    have hτeq := (gt_carrier_unique gt hτ hτ''_face hwp hws
      (fun u hu => (Finset.mem_filter.mp hu).2) hws'' (hwsum.trans (hxy.trans hwsum''.symm))).1
    exact hnot (hsub.trans (hτeq.symm ▸ hsub''))
  -- Cone representation of openStarSimplex gt τ₀
  have hcone_mem : ∀ y ∈ Lset, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ((1 - s) • p + s • y) ∈ gt.K.space ∧
      (((1 - s) • p + s • y) ∈ emb.Φ '' openStarSimplex gt τ₀ ↔ s < 1) := by
    intro y hy s ⟨hs0, hs1⟩
    obtain ⟨τ', hτ', hyτ'⟩ := Set.mem_iUnion₂.mp hy
    obtain ⟨_, _, τ, hτ, hsub'⟩ := (hlink_iff τ').mp hτ'
    have hτ_face : τ ∈ gt.K.faces := ((hstar_iff τ).mp hτ).1
    have hτ₀_sub : τ₀ ⊆ τ := ((hstar_iff τ).mp hτ).2
    obtain ⟨w', hw'nn, hw's, hw'sum⟩ := Finset.mem_convexHull'.mp hyτ'
    let w : (ℕ →₀ ℝ) → ℝ := fun u =>
      (if u ∈ τ₀ then (1 - s) * (τ₀.card : ℝ)⁻¹ else 0) + (if u ∈ τ' then s * w' u else 0)
    have hwnn : ∀ u ∈ τ, 0 ≤ w u := by
      intro u _
      dsimp only [w]
      apply add_nonneg
      · split_ifs
        · exact mul_nonneg (sub_nonneg.mpr hs1) (inv_nonneg.mpr hτ₀_card_pos.le)
        · exact le_rfl
      · split_ifs with hu'
        · exact mul_nonneg hs0 (hw'nn u hu')
        · exact le_rfl
    have hws : ∑ u ∈ τ, w u = 1 := by
      dsimp only [w]
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
      have hf1 : τ.filter (fun u => u ∈ τ₀) = τ₀ := by
        ext u; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hτ₀_sub h, h⟩⟩
      have hf2 : τ.filter (fun u => u ∈ τ') = τ' := by
        ext u; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub' h, h⟩⟩
      rw [hf1, hf2, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
        mul_comm (τ₀.card : ℝ) (1 - s), mul_assoc, mul_inv_cancel₀ (ne_of_gt hτ₀_card_pos),
        mul_one, ← Finset.mul_sum, hw's, mul_one]
      ring
    have hwsum : ∑ u ∈ τ, w u • u = (1 - s) • p + s • y := by
      dsimp only [w]
      simp only [add_smul, Finset.sum_add_distrib]
      have hs1_eq : ∑ u ∈ τ, (if u ∈ τ₀ then (1 - s) * (τ₀.card : ℝ)⁻¹ else 0) • u = (1 - s) • p := by
        have : ∑ u ∈ τ, (if u ∈ τ₀ then (1 - s) * (τ₀.card : ℝ)⁻¹ else 0) • u =
            ∑ u ∈ τ₀, ((1 - s) * (τ₀.card : ℝ)⁻¹) • u := by
          rw [← Finset.sum_subset hτ₀_sub]
          · exact Finset.sum_congr rfl fun u hu => by rw [if_pos hu]
          · intro u _ hu; rw [if_neg hu, zero_smul]
        rw [this]
        dsimp only [p]
        rw [smul_smul, Finset.smul_sum]
      have hs2_eq : ∑ u ∈ τ, (if u ∈ τ' then s * w' u else 0) • u = s • y := by
        have : ∑ u ∈ τ, (if u ∈ τ' then s * w' u else 0) • u =
            ∑ u ∈ τ', (s * w' u) • u := by
          rw [← Finset.sum_subset hsub']
          · exact Finset.sum_congr rfl fun u hu => by rw [if_pos hu]
          · intro u _ hu; rw [if_neg hu, zero_smul]
        rw [this, ← hw'sum, Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ => mul_smul _ _ _
      rw [hs1_eq, hs2_eq]
    have hsp : (1 - s) • p + s • y ∈ gt.K.space :=
      Geometry.SimplicialComplex.mem_space_iff.mpr
        ⟨τ, hτ_face, Finset.mem_convexHull'.mpr ⟨w, hwnn, hws, hwsum⟩⟩
    refine ⟨hsp, ⟨?_, ?_⟩⟩
    · intro hmem
      by_contra hge
      have hs_eq : s = 1 := le_antisymm hs1 (not_lt.mp hge)
      rw [hs_eq, sub_self, zero_smul, zero_add, one_smul] at hmem
      exact hLset_not_star y hy hmem
    · intro hslt
      obtain ⟨x, hx⟩ := gt.space_eq ▸ hsp
      let τp := τ.filter (fun u => 0 < w u)
      have hsubp : τp ⊆ τ := Finset.filter_subset _ τ
      have hτ₀_p : τ₀ ⊆ τp := by
        intro u hu
        refine Finset.mem_filter.mpr ⟨hτ₀_sub hu, ?_⟩
        dsimp only [w]
        rw [if_pos hu]
        have h1 : 0 < (1 - s) * (τ₀.card : ℝ)⁻¹ :=
          mul_pos (sub_pos.mpr hslt) (inv_pos.mpr hτ₀_card_pos)
        have h2 : 0 ≤ if u ∈ τ' then s * w' u else 0 := by
          split_ifs with hu'
          · exact mul_nonneg hs0 (hw'nn u hu')
          · exact le_rfl
        linarith
      have hnep : τp.Nonempty := hτ₀_ne.mono hτ₀_p
      have hwsp : ∑ u ∈ τp, w u = 1 := by
        rw [← hws]
        refine Finset.sum_subset hsubp fun u hu hu' => ?_
        have : ¬ 0 < w u := fun hp => hu' (Finset.mem_filter.mpr ⟨hu, hp⟩)
        linarith [hwnn u hu]
      have hwsump : ∑ u ∈ τp, w u • u = emb.Φ x := by
        rw [hx, ← hwsum]
        refine Finset.sum_subset hsubp fun u hu hu' => ?_
        have : ¬ 0 < w u := fun hp => hu' (Finset.mem_filter.mpr ⟨hu, hp⟩)
        have h0 : w u = 0 := le_antisymm (not_lt.mp this) (hwnn u hu)
        rw [h0, zero_smul]
      exact ⟨x, ⟨τp, w, (gt.K.isRelLowerSet_faces hτ_face).2 hsubp hnep, hτ₀_p,
        fun u hu => (Finset.mem_filter.mp hu).2, hwsp, hwsump⟩, hx⟩
  -- Existence and uniqueness of cone coordinates on openStarSimplex gt τ₀ \ {p}
  have hcone_exists : ∀ z ∈ emb.Φ '' openStarSimplex gt τ₀, z ≠ p →
      ∃ s ∈ Set.Ioo (0 : ℝ) 1, ∃ y ∈ Lset, (1 - s) • p + s • y = z := by
    rintro z ⟨x, ⟨τ, w, hτ, hsub, hwp, hws, hwsum⟩, rfl⟩ hzp
    obtain ⟨v_min, hv_min_mem, hv_min_le⟩ := Finset.exists_min_image τ₀ w hτ₀_ne
    let wmin : ℝ := w v_min
    have hwmin_pos : 0 < wmin := hwp v_min (hsub hv_min_mem)
    let a : ℝ := (τ₀.card : ℝ) * wmin
    have ha_pos : 0 < a := mul_pos hτ₀_card_pos hwmin_pos
    have ha_le : a ≤ 1 := by
      calc a = ∑ _u ∈ τ₀, wmin := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ τ₀, w u := Finset.sum_le_sum fun u hu => hv_min_le u hu
        _ ≤ ∑ u ∈ τ, w u := Finset.sum_le_sum_of_subset_of_nonneg hsub fun u hu _ => (hwp u hu).le
        _ = 1 := hws
    have ha_lt : a < 1 := by
      refine lt_of_le_of_ne ha_le fun ha1 => hzp ?_
      have hsum_τ₀_eq : ∑ u ∈ τ₀, w u = 1 := by
        have h1 : (1 : ℝ) ≤ ∑ u ∈ τ₀, w u := by
          rw [← ha1]; dsimp only [a]; rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum fun u hu => hv_min_le u hu
        have h2 : ∑ u ∈ τ₀, w u ≤ 1 := by
          rw [← hws]; exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun u hu _ => (hwp u hu).le
        linarith
      have hτ_eq : τ = τ₀ := by
        refine Finset.Subset.antisymm (fun u hu => ?_) hsub
        by_contra hu0
        have hlt : ∑ v ∈ τ₀, w v < ∑ v ∈ τ, w v := by
          have := Finset.add_sum_erase τ w hu
          have hsub' : τ₀ ⊆ τ.erase u := fun v hv =>
            Finset.mem_erase.mpr ⟨fun heq => hu0 (heq ▸ hv), hsub hv⟩
          have hle' : ∑ v ∈ τ₀, w v ≤ ∑ v ∈ τ.erase u, w v :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub' fun v hv _ =>
              (hwp v (Finset.mem_of_mem_erase hv)).le
          linarith [hwp u hu]
        linarith
      have hw_eq : ∀ u ∈ τ₀, w u = wmin := by
        intro u hu
        by_contra hne
        have hgt : wmin < w u := lt_of_le_of_ne (hv_min_le u hu) (Ne.symm hne)
        have hlt : ∑ v ∈ τ₀, wmin < ∑ v ∈ τ₀, w v :=
          Finset.sum_lt_sum (fun v hv => hv_min_le v hv) ⟨u, hu, hgt⟩
        rw [Finset.sum_const, nsmul_eq_mul] at hlt
        linarith
      have hwmin_eq : wmin = (τ₀.card : ℝ)⁻¹ := by
        have : (τ₀.card : ℝ) * wmin = 1 := ha1
        exact eq_inv_of_mul_eq_one_right this
      rw [← hwsum, hτ_eq, ← hp_sum_eq]
      exact Finset.sum_congr rfl fun u hu => by rw [hw_eq u hu, hwmin_eq]
    let s : ℝ := 1 - a
    have hs_pos : 0 < s := sub_pos.mpr ha_lt
    have hs_lt : s < 1 := by dsimp only [s]; linarith
    let τ' : Finset (ℕ →₀ ℝ) := τ.erase v_min
    have hτ'_ne : τ'.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hτ_sing : τ = {v_min} := by
        ext u; simp only [Finset.mem_singleton]
        exact ⟨fun hu => by by_contra hne; exact Finset.notMem_empty u (hemp ▸ Finset.mem_erase.mpr ⟨hne, hu⟩),
          fun hu => hu ▸ hsub hv_min_mem⟩
      have hτ₀_sing : τ₀ = {v_min} := by
        refine Finset.Subset.antisymm (hsub.trans (by rw [hτ_sing]))
          (Finset.singleton_subset_iff.mpr hv_min_mem)
      have hw1 : w v_min = 1 := by simpa [hτ_sing] using hws
      have : a = 1 := by dsimp only [a, wmin]; rw [hτ₀_sing, Finset.card_singleton]; simp [hw1]
      linarith
    have hnot_sub : ¬ τ₀ ⊆ τ' := fun h => (Finset.notMem_erase v_min τ) (h hv_min_mem)
    have hτ'_link : τ' ∈ linkBdryFaces :=
      (hlink_iff τ').mpr ⟨hτ'_ne, hnot_sub, τ, (hstar_iff τ).mpr ⟨hτ, hsub⟩, Finset.erase_subset _ _⟩
    let w' : (ℕ →₀ ℝ) → ℝ := fun u => s⁻¹ * (w u - if u ∈ τ₀ then wmin else 0)
    have hw'nn : ∀ u ∈ τ', 0 ≤ w' u := by
      intro u hu
      refine mul_nonneg (inv_nonneg.mpr hs_pos.le) ?_
      split_ifs with hu0
      · linarith [hv_min_le u hu0]
      · linarith [hwp u (Finset.mem_of_mem_erase hu)]
    have h0_vmin : w v_min - (if v_min ∈ τ₀ then wmin else 0) = 0 := by
      rw [if_pos hv_min_mem]; dsimp only [wmin]; ring
    have hw's : ∑ u ∈ τ', w' u = 1 := by
      dsimp only [w']
      rw [← Finset.mul_sum]
      have hfull : ∑ u ∈ τ', (w u - if u ∈ τ₀ then wmin else 0) =
          ∑ u ∈ τ, (w u - if u ∈ τ₀ then wmin else 0) := by
        rw [← Finset.add_sum_erase τ _ (hsub hv_min_mem), h0_vmin, zero_add]
      rw [hfull, Finset.sum_sub_distrib, hws]
      have hsub_sum : ∑ u ∈ τ, (if u ∈ τ₀ then wmin else 0) = a := by
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_congr rfl fun u hu => if_pos hu, Finset.sum_const, nsmul_eq_mul]
        · intro u _ hu; exact if_neg hu
      rw [hsub_sum]
      exact inv_mul_cancel₀ (ne_of_gt hs_pos)
    let y : ℕ →₀ ℝ := ∑ u ∈ τ', w' u • u
    have hyL : y ∈ Lset :=
      Set.mem_iUnion₂.mpr ⟨τ', hτ'_link, Finset.mem_convexHull'.mpr ⟨w', hw'nn, hw's, rfl⟩⟩
    refine ⟨s, ⟨hs_pos, hs_lt⟩, y, hyL, ?_⟩
    have h1ms : 1 - s = a := by dsimp only [s]; ring
    rw [h1ms]
    have hap : a • p = ∑ u ∈ τ, (if u ∈ τ₀ then wmin else 0) • u := by
      dsimp only [a, p]
      rw [smul_smul, mul_assoc, mul_comm wmin, ← mul_assoc,
        mul_inv_cancel₀ (ne_of_gt hτ₀_card_pos), one_mul, Finset.smul_sum]
      rw [← Finset.sum_subset hsub]
      · exact Finset.sum_congr rfl fun u hu => by rw [if_pos hu]
      · intro u _ hu; rw [if_neg hu, zero_smul]
    have hsy : s • y = ∑ u ∈ τ, (w u - if u ∈ τ₀ then wmin else 0) • u := by
      dsimp only [y, w']
      rw [Finset.smul_sum]
      have hterm : ∑ u ∈ τ', s • (s⁻¹ * (w u - if u ∈ τ₀ then wmin else 0)) • u =
          ∑ u ∈ τ', (w u - if u ∈ τ₀ then wmin else 0) • u :=
        Finset.sum_congr rfl fun u _ => by
          rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hs_pos), one_mul]
      rw [hterm, ← Finset.add_sum_erase τ _ (hsub hv_min_mem), h0_vmin, zero_smul, zero_add]
    rw [hap, hsy, ← Finset.sum_add_distrib]
    have hcomb : ∑ u ∈ τ, ((if u ∈ τ₀ then wmin else 0) • u +
        (w u - if u ∈ τ₀ then wmin else 0) • u) = ∑ u ∈ τ, w u • u :=
      Finset.sum_congr rfl fun u _ => by rw [← add_smul, add_sub_cancel]
    rw [hcomb, hwsum]
  have hcone_unique : ∀ s₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ s₂ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ y₁ ∈ Lset, ∀ y₂ ∈ Lset,
      (1 - s₁) • p + s₁ • y₁ = (1 - s₂) • p + s₂ • y₂ → s₁ = s₂ ∧ y₁ = y₂ := by
    intro s₁ hs₁ s₂ hs₂ y₁ hy₁ y₂ hy₂ heq
    -- Helper: extract minimum τ₀-weight = (1 - s) * card⁻¹
    have hex_w : ∀ (s : ℝ) (y : ℕ →₀ ℝ), s ∈ Set.Ioo (0 : ℝ) 1 → y ∈ Lset →
        ∃ (τp : Finset (ℕ →₀ ℝ)) (w : (ℕ →₀ ℝ) → ℝ),
          τp ∈ gt.K.faces ∧ τ₀ ⊆ τp ∧ (∀ u ∈ τp, 0 < w u) ∧ ∑ u ∈ τp, w u = 1 ∧
          ∑ u ∈ τp, w u • u = (1 - s) • p + s • y ∧
          (∀ u ∈ τ₀, (1 - s) * (τ₀.card : ℝ)⁻¹ ≤ w u) ∧
          (∃ u ∈ τ₀, w u = (1 - s) * (τ₀.card : ℝ)⁻¹) := by
      intro s y ⟨hs0, hs1⟩ hy
      obtain ⟨τ', hτ', hyτ'⟩ := Set.mem_iUnion₂.mp hy
      obtain ⟨_, hnot, τ, hτ, hsub'⟩ := (hlink_iff τ').mp hτ'
      have hτ_face := ((hstar_iff τ).mp hτ).1
      have hτ₀_sub := ((hstar_iff τ).mp hτ).2
      obtain ⟨w', hw'nn, hw's, hw'sum⟩ := Finset.mem_convexHull'.mp hyτ'
      let w : (ℕ →₀ ℝ) → ℝ := fun u =>
        (if u ∈ τ₀ then (1 - s) * (τ₀.card : ℝ)⁻¹ else 0) + (if u ∈ τ' then s * w' u else 0)
      have hwnn : ∀ u ∈ τ, 0 ≤ w u := fun u _ => add_nonneg
        (by
          split_ifs
          · exact mul_nonneg (sub_nonneg.mpr hs1.le) (inv_nonneg.mpr hτ₀_card_pos.le)
          · exact le_rfl)
        (by
          split_ifs with hu'
          · exact mul_nonneg hs0.le (hw'nn u hu')
          · exact le_rfl)
      have hws : ∑ u ∈ τ, w u = 1 := by
        dsimp only [w]
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
        have hf1 : τ.filter (fun u => u ∈ τ₀) = τ₀ := by
          ext u; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hτ₀_sub h, h⟩⟩
        have hf2 : τ.filter (fun u => u ∈ τ') = τ' := by
          ext u; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub' h, h⟩⟩
        rw [hf1, hf2, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
          mul_comm (τ₀.card : ℝ) (1 - s), mul_assoc, mul_inv_cancel₀ (ne_of_gt hτ₀_card_pos),
          mul_one, ← Finset.mul_sum, hw's, mul_one]; ring
      have hwsum : ∑ u ∈ τ, w u • u = (1 - s) • p + s • y := by
        dsimp only [w]
        simp only [add_smul, Finset.sum_add_distrib]
        have h1 : ∑ u ∈ τ, (if u ∈ τ₀ then (1 - s) * (τ₀.card : ℝ)⁻¹ else 0) • u = (1 - s) • p := by
          rw [← Finset.sum_subset hτ₀_sub (fun u _ hu => by rw [if_neg hu, zero_smul])]
          rw [Finset.sum_congr rfl fun u hu => by rw [if_pos hu]]
          dsimp only [p]; rw [smul_smul, Finset.smul_sum]
        have h2 : ∑ u ∈ τ, (if u ∈ τ' then s * w' u else 0) • u = s • y := by
          rw [← Finset.sum_subset hsub' (fun u _ hu => by rw [if_neg hu, zero_smul])]
          rw [Finset.sum_congr rfl fun u hu => by rw [if_pos hu], ← hw'sum, Finset.smul_sum]
          exact Finset.sum_congr rfl fun _ _ => mul_smul _ _ _
        rw [h1, h2]
      let τp := τ.filter (fun u => 0 < w u)
      have hsubp : τp ⊆ τ := Finset.filter_subset _ τ
      have hτ₀_p : τ₀ ⊆ τp := fun u hu => Finset.mem_filter.mpr ⟨hτ₀_sub hu, by
        dsimp only [w]; rw [if_pos hu]
        have h1 := mul_pos (sub_pos.mpr hs1) (inv_pos.mpr hτ₀_card_pos)
        have h2 : 0 ≤ if u ∈ τ' then s * w' u else 0 := by
          split_ifs with hu'
          · exact mul_nonneg hs0.le (hw'nn u hu')
          · exact le_rfl
        linarith⟩
      have hwsp : ∑ u ∈ τp, w u = 1 := by
        rw [← hws]
        refine Finset.sum_subset hsubp fun u hu hu' => ?_
        have : ¬ 0 < w u := fun hp => hu' (Finset.mem_filter.mpr ⟨hu, hp⟩)
        linarith [hwnn u hu]
      have hwsump : ∑ u ∈ τp, w u • u = (1 - s) • p + s • y := by
        rw [← hwsum]
        refine Finset.sum_subset hsubp fun u hu hu' => ?_
        have : ¬ 0 < w u := fun hp => hu' (Finset.mem_filter.mpr ⟨hu, hp⟩)
        have h0 : w u = 0 := le_antisymm (not_lt.mp this) (hwnn u hu)
        rw [h0, zero_smul]
      obtain ⟨u₀, hu₀, hu₀not⟩ := Finset.not_subset.mp hnot
      refine ⟨τp, w, (gt.K.isRelLowerSet_faces hτ_face).2 hsubp (hτ₀_ne.mono hτ₀_p), hτ₀_p,
        fun u hu => (Finset.mem_filter.mp hu).2, hwsp, hwsump, ?_, ⟨u₀, hu₀, ?_⟩⟩
      · intro u hu
        dsimp only [w]; rw [if_pos hu]
        have : 0 ≤ if u ∈ τ' then s * w' u else 0 := by
          split_ifs with hu'
          · exact mul_nonneg hs0.le (hw'nn u hu')
          · exact le_rfl
        linarith
      · dsimp only [w]; rw [if_pos hu₀, if_neg hu₀not, add_zero]
    obtain ⟨τ₁, w₁, hτ₁, hsub₁, hw₁p, hw₁s, hw₁sum, hw₁ge, u₁, hu₁, hu₁eq⟩ := hex_w s₁ y₁ hs₁ hy₁
    obtain ⟨τ₂, w₂, hτ₂, hsub₂, hw₂p, hw₂s, hw₂sum, hw₂ge, u₂, hu₂, hu₂eq⟩ := hex_w s₂ y₂ hs₂ hy₂
    have ⟨_, hweq⟩ := gt_carrier_unique gt hτ₁ hτ₂ hw₁p hw₁s hw₂p hw₂s (hw₁sum.trans (heq.trans hw₂sum.symm))
    have h1 : (1 - s₂) * (τ₀.card : ℝ)⁻¹ ≤ (1 - s₁) * (τ₀.card : ℝ)⁻¹ := by
      rw [← hu₁eq, hweq u₁ (hsub₁ hu₁)]; exact hw₂ge u₁ hu₁
    have h2 : (1 - s₁) * (τ₀.card : ℝ)⁻¹ ≤ (1 - s₂) * (τ₀.card : ℝ)⁻¹ := by
      rw [← hu₂eq, ← hweq u₂ (hsub₁ hu₂)]; exact hw₁ge u₂ hu₂
    have hseq : s₁ = s₂ := by
      have hmul : (1 - s₁) * (τ₀.card : ℝ)⁻¹ = (1 - s₂) * (τ₀.card : ℝ)⁻¹ := le_antisymm h2 h1
      have := mul_right_cancel₀ (inv_ne_zero (ne_of_gt hτ₀_card_pos)) hmul
      linarith
    refine ⟨hseq, ?_⟩
    subst hseq
    have hsm : s₁ • y₁ = s₁ • y₂ := add_left_cancel heq
    have := congr_arg (fun z => s₁⁻¹ • z) hsm
    simpa only [smul_smul, inv_mul_cancel₀ (ne_of_gt hs₁.1), one_smul] using this
  -- Local affine chart left inverse at x0
  obtain ⟨eChart, W, Lchart, heAtlas, hWopen, hx0W, hWsub, hLchart⟩ := emb.local_chart_inv x0
  let L0 : (ℕ →₀ ℝ) →ᵃ[ℝ] (Fin n → ℝ) := Lchart - AffineMap.const ℝ (ℕ →₀ ℝ) (eChart x0)
  have hL0_apply : ∀ z, L0 z = Lchart z - eChart x0 := fun _ => rfl
  have hL0_p : L0 p = 0 := by rw [hL0_apply, ← hx0_eq, hLchart x0 hx0W, sub_self]
  have hL0_W : ∀ x ∈ W, L0 (emb.Φ x) = eChart x - eChart x0 := fun x hx => by
    rw [hL0_apply, hLchart x hx]
  have hL0_lin : ∀ z, L0.linear (z - p) = L0 z := by
    intro z
    have h := L0.map_vadd p (z - p)
    simp only [vadd_eq_add, sub_add_cancel, hL0_p, add_zero] at h
    exact h.symm
  have hL0_cone : ∀ (s : ℝ) (z : ℕ →₀ ℝ), L0 ((1 - s) • p + s • z) = s • L0 z := by
    intro s z
    have heq : (1 - s) • p + s • z = s • (z - p) + p := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [heq]
    have h := L0.map_vadd p (s • (z - p))
    simp only [vadd_eq_add, map_smul, hL0_p, add_zero] at h
    rw [h, hL0_lin]
  -- Find ε ∈ (0, 1) such that ∀ y ∈ Lset, ∀ s ∈ [0, ε], (1 - s) • p + s • y ∈ emb.Φ '' W
  have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∀ y ∈ Lset, ∀ s ∈ Set.Icc (0 : ℝ) ε, (1 - s) • p + s • y ∈ emb.Φ '' W := by
    let SM : Set X := {x : X | emb.Φ x 0 ≤ (M0 : ℝ) + 1}
    have hSM_comp : IsCompact SM := emb.isCompact_sublevel ((M0 : ℝ) + 1)
    have hπ_cont : Continuous (fun x : X => π (emb.Φ x)) :=
      continuous_pi fun i => (emb.coord_pl i.val).1
    have hKbad_comp : IsCompact ((fun x : X => π (emb.Φ x)) '' (SM ∩ Wᶜ)) :=
      (hSM_comp.inter_right hWopen.isClosed_compl).image hπ_cont
    have hπp_not : π p ∉ (fun x : X => π (emb.Φ x)) '' (SM ∩ Wᶜ) := by
      rintro ⟨x, ⟨hxSM, hxW⟩, hπeq⟩
      have hΦeq : emb.Φ x = p := by
        ext t
        by_cases ht : t < D
        · exact congr_fun hπeq ⟨t, ht⟩
        · rw [emb.slice_vanish M0 x hxSM t (not_lt.mp ht), hp_vanish t (not_lt.mp ht)]
      exact hxW (emb.injective (hΦeq.trans hx0_eq.symm) ▸ hx0W)
    obtain ⟨δ1, hδ1pos, hδ1sub⟩ :=
      Metric.isOpen_iff.mp hKbad_comp.isClosed.isOpen_compl (π p) hπp_not
    have hπL_comp : IsCompact (π '' Lset) := by
      have : π '' Lset = ⋃ τ' ∈ linkBdryFaces, convexHull ℝ ((τ'.image π : Finset (Fin D → ℝ)) : Set (Fin D → ℝ)) := by
        ext z
        simp only [Lset, Set.mem_image, Set.mem_iUnion, exists_prop]
        constructor
        · rintro ⟨y, ⟨τ', hτ', hy⟩, rfl⟩
          refine ⟨τ', hτ', ?_⟩
          have : π '' (τ' : Set (ℕ →₀ ℝ)) = ((τ'.image π : Finset (Fin D → ℝ)) : Set (Fin D → ℝ)) := by
            ext w; simp
          rw [← this, ← LinearMap.image_convexHull]
          exact ⟨y, hy, rfl⟩
        · rintro ⟨τ', hτ', hz⟩
          have : π '' (τ' : Set (ℕ →₀ ℝ)) = ((τ'.image π : Finset (Fin D → ℝ)) : Set (Fin D → ℝ)) := by
            ext w; simp
          rw [← this, ← LinearMap.image_convexHull] at hz
          obtain ⟨y, hy, rfl⟩ := hz
          exact ⟨y, ⟨τ', hτ', hy⟩, rfl⟩
      rw [this]
      exact linkBdryFaces.isCompact_biUnion fun τ' _ =>
        Set.Finite.isCompact_convexHull (𝕜 := ℝ) (τ'.image π).finite_toSet
    obtain ⟨RL, hRL⟩ := hπL_comp.isBounded.subset_closedBall (π p)
    let R0 : ℝ := max RL 0
    have hR0nn : 0 ≤ R0 := le_max_right RL 0
    let ε : ℝ := min (1 / 2) (δ1 / (2 * (R0 + 1)))
    have hεpos : 0 < ε := lt_min (by norm_num) (div_pos hδ1pos (by linarith))
    have hεlt : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    refine ⟨ε, hεpos, hεlt, fun y hy s ⟨hs0, hsε⟩ => ?_⟩
    have hsp := (hcone_mem y hy s ⟨hs0, hsε.trans hεlt.le⟩).1
    obtain ⟨x, hx⟩ := gt.space_eq ▸ hsp
    have hxSM : x ∈ SM := by
      have hx_star := (hcone_mem y hy s ⟨hs0, hsε.trans hεlt.le⟩).2.mpr (lt_of_le_of_lt hsε hεlt)
      obtain ⟨x', hx'st, hx'eq⟩ := hx_star
      have : x = x' := emb.injective (hx.trans hx'eq.symm)
      exact this ▸ hstar_sublevel x' hx'st
    have hdist : dist (π (emb.Φ x)) (π p) < δ1 := by
      have hπsub : π (emb.Φ x) - π p = s • (π y - π p) := by
        rw [hx, ← map_sub]
        have h1 : (1 - s) • p + s • y - p = s • (y - p) := by
          rw [sub_smul, one_smul, smul_sub]; abel
        rw [h1, map_smul, map_sub]
      rw [dist_eq_norm, hπsub, norm_smul, Real.norm_of_nonneg hs0, ← dist_eq_norm]
      have hdy : dist (π y) (π p) ≤ R0 :=
        le_trans (Metric.mem_closedBall.mp (hRL ⟨y, hy, rfl⟩)) (le_max_left RL 0)
      have hε2 : ε ≤ δ1 / (2 * (R0 + 1)) := min_le_right _ _
      calc s * dist (π y) (π p) ≤ ε * R0 := mul_le_mul hsε hdy dist_nonneg hεpos.le
        _ ≤ (δ1 / (2 * (R0 + 1))) * R0 := mul_le_mul_of_nonneg_right hε2 hR0nn
        _ < δ1 := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (R0 + 1))]
          nlinarith
    have hxW : x ∈ W := by
      by_contra hnotW
      exact hδ1sub (Metric.mem_ball.mpr hdist) ⟨x, ⟨hxSM, hnotW⟩, rfl⟩
    exact ⟨x, hxW, hx⟩
  obtain ⟨ε, hεpos, hεlt, hεW⟩ := hε_ex
  -- Ray uniqueness and non-vanishing on Lset
  have hL0_ne_zero : ∀ y ∈ Lset, L0 y ≠ 0 := by
    intro y hy h0
    obtain ⟨x, hxW, hxeq⟩ := hεW y hy ε ⟨hεpos.le, le_rfl⟩
    have hex : eChart x = eChart x0 := by
      have : eChart x - eChart x0 = 0 := by
        rw [← hL0_W x hxW, hxeq, hL0_cone, h0, smul_zero]
      exact sub_eq_zero.mp this
    have hx_eq : x = x0 := eChart.injOn (hWsub hxW) (hWsub hx0W) hex
    have hpeq : (1 - ε) • p + ε • y = p := hxeq.symm.trans (hx_eq ▸ hx0_eq)
    have hεy : ε • (y - p) = 0 := by
      have h1 : ε • (y - p) = (1 - ε) • p + ε • y - p := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [h1, hpeq, sub_self]
    have hyp : y = p := by
      have := congr_arg (fun z => ε⁻¹ • z) hεy
      simp only [smul_smul, inv_mul_cancel₀ (ne_of_gt hεpos), one_smul, smul_zero] at this
      exact sub_eq_zero.mp this
    exact hLset_not_star y hy ⟨x0, hx0_mem, hx0_eq.trans hyp.symm⟩
  have hray_uniq : ∀ y₁ ∈ Lset, ∀ y₂ ∈ Lset, ∀ t₁ t₂ : ℝ, 0 < t₁ → 0 < t₂ →
      t₁ • L0 y₁ = t₂ • L0 y₂ → t₁ = t₂ ∧ y₁ = y₂ := by
    intro y₁ hy₁ y₂ hy₂ t₁ t₂ ht₁ ht₂ hteq
    let c : ℝ := ε / (t₁ + t₂)
    have hcpos : 0 < c := div_pos hεpos (add_pos ht₁ ht₂)
    let s₁ : ℝ := c * t₁
    let s₂ : ℝ := c * t₂
    have hs₁_pos : 0 < s₁ := mul_pos hcpos ht₁
    have hs₂_pos : 0 < s₂ := mul_pos hcpos ht₂
    have hs₁_lt : s₁ < ε := by
      dsimp only [s₁, c]; rw [div_mul_eq_mul_div, div_lt_iff₀ (add_pos ht₁ ht₂)]; nlinarith
    have hs₂_lt : s₂ < ε := by
      dsimp only [s₂, c]; rw [div_mul_eq_mul_div, div_lt_iff₀ (add_pos ht₁ ht₂)]; nlinarith
    obtain ⟨x₁, hx₁W, hx₁eq⟩ := hεW y₁ hy₁ s₁ ⟨hs₁_pos.le, hs₁_lt.le⟩
    obtain ⟨x₂, hx₂W, hx₂eq⟩ := hεW y₂ hy₂ s₂ ⟨hs₂_pos.le, hs₂_lt.le⟩
    have he_eq : eChart x₁ = eChart x₂ := by
      have h1 : eChart x₁ - eChart x0 = c • (t₁ • L0 y₁) := by
        rw [← hL0_W x₁ hx₁W, hx₁eq, hL0_cone, smul_smul]
      have h2 : eChart x₂ - eChart x0 = c • (t₂ • L0 y₂) := by
        rw [← hL0_W x₂ hx₂W, hx₂eq, hL0_cone, smul_smul]
      have h12 : eChart x₁ - eChart x0 = eChart x₂ - eChart x0 := by rw [h1, h2, hteq]
      exact sub_left_inj.mp h12
    have hx_eq : x₁ = x₂ := eChart.injOn (hWsub hx₁W) (hWsub hx₂W) he_eq
    have hzeq : (1 - s₁) • p + s₁ • y₁ = (1 - s₂) • p + s₂ • y₂ :=
      hx₁eq.symm.trans (hx_eq ▸ hx₂eq)
    have ⟨hs_eq, hy_eq⟩ := hcone_unique s₁ ⟨hs₁_pos, hs₁_lt.trans hεlt⟩
      s₂ ⟨hs₂_pos, hs₂_lt.trans hεlt⟩ y₁ hy₁ y₂ hy₂ hzeq
    exact ⟨mul_left_cancel₀ (ne_of_gt hcpos) hs_eq, hy_eq⟩
  -- Ray surjectivity: every nonzero u ∈ ℝ^n lies on a ray through L0 '' Lset
  have hray_exists : ∀ u : Fin n → ℝ, u ≠ 0 → ∃ t : ℝ, 0 < t ∧ ∃ y ∈ Lset, t • L0 y = u := by
    have hopen_star : IsOpen (openStarSimplex gt τ₀) := by
      rw [openStarSimplex_eq_biInter gt hτ₀_ne]
      exact isOpen_biInter_finset fun v _ => isOpen_openStarVertex gt v
    let Uimg : Set (Fin n → ℝ) := eChart.target ∩ eChart.symm ⁻¹' (W ∩ openStarSimplex gt τ₀)
    have hUimg_open : IsOpen Uimg :=
      eChart.continuousOn_invFun.isOpen_inter_preimage eChart.open_target (hWopen.inter hopen_star)
    have hx0_img : eChart x0 ∈ Uimg :=
      ⟨eChart.map_source (hWsub hx0W), by
        change eChart.symm (eChart x0) ∈ W ∩ openStarSimplex gt τ₀
        rw [eChart.left_inv (hWsub hx0W)]; exact ⟨hx0W, hx0_mem⟩⟩
    obtain ⟨δ2, hδ2pos, hδ2sub⟩ := Metric.isOpen_iff.mp hUimg_open (eChart x0) hx0_img
    intro u hu
    have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let r : ℝ := (δ2 / 2) / ‖u‖
    have hrpos : 0 < r := div_pos (half_pos hδ2pos) hunorm
    have hball : eChart x0 + r • u ∈ Metric.ball (eChart x0) δ2 := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hrpos.le]
      dsimp only [r]
      rw [div_mul_cancel₀ _ (ne_of_gt hunorm)]
      linarith
    have hmemU := hδ2sub hball
    let x1 : X := eChart.symm (eChart x0 + r • u)
    have hx1W : x1 ∈ W := hmemU.2.1
    have hx1st : x1 ∈ openStarSimplex gt τ₀ := hmemU.2.2
    have hex1 : eChart x1 = eChart x0 + r • u := eChart.right_inv hmemU.1
    have hΦx1_ne : emb.Φ x1 ≠ p := by
      intro heq
      have hx1_eq : x1 = x0 := emb.injective (heq.trans hx0_eq.symm)
      have hru0 : r • u = 0 := by
        have h1 : eChart x0 + r • u = eChart x0 := (hx1_eq ▸ hex1).symm
        exact add_eq_left.mp h1
      rcases smul_eq_zero.mp hru0 with hr0 | hu0
      · exact (ne_of_gt hrpos) hr0
      · exact hu hu0
    obtain ⟨s, ⟨hs0, _⟩, y, hyL, hzy⟩ := hcone_exists (emb.Φ x1) ⟨x1, hx1st, rfl⟩ hΦx1_ne
    have hL0eq : r • u = s • L0 y := by
      calc r • u = eChart x1 - eChart x0 := by rw [hex1, add_sub_cancel_left]
        _ = L0 (emb.Φ x1) := (hL0_W x1 hx1W).symm
        _ = L0 ((1 - s) • p + s • y) := by rw [hzy]
        _ = s • L0 y := hL0_cone s y
    refine ⟨s / r, div_pos hs0 hrpos, y, hyL, ?_⟩
    rw [div_eq_mul_inv, mul_comm, mul_smul, ← hL0eq, smul_smul,
      inv_mul_cancel₀ (ne_of_gt hrpos), one_smul]
  -- Define rayScale and rayPoint on ℝ^n \ {0}
  let rayScale : (Fin n → ℝ) → ℝ := fun u =>
    if h : u ≠ 0 then (hray_exists u h).choose else 1
  let rayPoint : (Fin n → ℝ) → (ℕ →₀ ℝ) := fun u =>
    if h : u ≠ 0 then (hray_exists u h).choose_spec.2.choose else p
  have hray_spec : ∀ u : Fin n → ℝ, u ≠ 0 →
      0 < rayScale u ∧ rayPoint u ∈ Lset ∧ rayScale u • L0 (rayPoint u) = u := by
    intro u hu
    dsimp only [rayScale, rayPoint]
    rw [dif_pos hu, dif_pos hu]
    exact ⟨(hray_exists u hu).choose_spec.1,
      (hray_exists u hu).choose_spec.2.choose_spec.1,
      (hray_exists u hu).choose_spec.2.choose_spec.2⟩
  -- Linear independence of L0 on every τ' ∈ linkBdryFaces
  have hL0_linIndep : ∀ τ' ∈ linkBdryFaces, LinearIndependent ℝ (fun v : τ' => L0 (v : ℕ →₀ ℝ)) := by
    intro τ' hτ'
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let cp : τ' → ℝ := fun v => max (c v) 0
    let cm : τ' → ℝ := fun v => max (-c v) 0
    have hcp_nn : ∀ v, 0 ≤ cp v := fun v => le_max_right _ _
    have hcm_nn : ∀ v, 0 ≤ cm v := fun v => le_max_right _ _
    have hc_eq : ∀ v, c v = cp v - cm v := fun v => by
      dsimp only [cp, cm]
      rcases le_total (c v) 0 with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
    have heq_pm : ∑ v : τ', cp v • L0 v.1 = ∑ v : τ', cm v • L0 v.1 := by
      have : ∑ v : τ', (cp v - cm v) • L0 v.1 = 0 := by
        simpa only [← hc_eq] using hc
      simp only [sub_smul, Finset.sum_sub_distrib] at this
      exact sub_eq_zero.mp this
    let Sp : ℝ := ∑ v : τ', cp v
    let Sm : ℝ := ∑ v : τ', cm v
    have hSp_nn : 0 ≤ Sp := Finset.sum_nonneg fun v _ => hcp_nn v
    have hSm_nn : 0 ≤ Sm := Finset.sum_nonneg fun v _ => hcm_nn v
    have hSp_eq_Sm : Sp = Sm ∧ ∀ v : τ', cp v = cm v := by
      by_cases hSp0 : Sp = 0
      · have hcp0 : ∀ v : τ', cp v = 0 := fun v =>
          (Finset.sum_eq_zero_iff_of_nonneg fun u _ => hcp_nn u).mp hSp0 v (Finset.mem_univ v)
        have hsum_m0 : ∑ v : τ', cm v • L0 v.1 = 0 := by
          rw [← heq_pm]; exact Finset.sum_eq_zero fun v _ => by rw [hcp0 v, zero_smul]
        by_cases hSm0 : Sm = 0
        · have hcm0 : ∀ v : τ', cm v = 0 := fun v =>
            (Finset.sum_eq_zero_iff_of_nonneg fun u _ => hcm_nn u).mp hSm0 v (Finset.mem_univ v)
          exact ⟨hSp0.trans hSm0.symm, fun v => (hcp0 v).trans (hcm0 v).symm⟩
        · exfalso
          have hSmpos : 0 < Sm := lt_of_le_of_ne hSm_nn (Ne.symm hSm0)
          let ym : ℕ →₀ ℝ := ∑ v : τ', (Sm⁻¹ * cm v) • v.1
          have hym_w : ∑ v : τ', Sm⁻¹ * cm v = 1 := by
            rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hSm0
          have hymL : ym ∈ Lset := by
            refine Set.mem_iUnion₂.mpr ⟨τ', hτ', Finset.mem_convexHull'.mpr
              ⟨fun u => if hu : u ∈ τ' then Sm⁻¹ * cm ⟨u, hu⟩ else 0, ?_, ?_, ?_⟩⟩
            · intro u hu; dsimp only; rw [dif_pos hu]; exact mul_nonneg (inv_nonneg.mpr hSmpos.le) (hcm_nn _)
            · rw [← Finset.sum_attach τ']
              exact (Finset.sum_congr rfl fun v _ => by rw [dif_pos v.2]).trans hym_w
            · rw [← Finset.sum_attach τ']
              exact Finset.sum_congr rfl fun v _ => by dsimp only; rw [dif_pos v.2]
          have hL0ym : L0 ym = 0 := by
            have h1 : ym - p = ∑ v : τ', (Sm⁻¹ * cm v) • (v.1 - p) := by
              dsimp only [ym]
              simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hym_w, one_smul]
            rw [← hL0_lin ym, h1, map_sum]
            simp only [map_smul, hL0_lin, mul_smul, ← Finset.smul_sum, hsum_m0, smul_zero]
          exact hL0_ne_zero ym hymL hL0ym
      · have hSppos : 0 < Sp := lt_of_le_of_ne hSp_nn (Ne.symm hSp0)
        by_cases hSm0 : Sm = 0
        · exfalso
          have hcm0 : ∀ v : τ', cm v = 0 := fun v =>
            (Finset.sum_eq_zero_iff_of_nonneg fun u _ => hcm_nn u).mp hSm0 v (Finset.mem_univ v)
          have hsum_p0 : ∑ v : τ', cp v • L0 v.1 = 0 := by
            rw [heq_pm]; exact Finset.sum_eq_zero fun v _ => by rw [hcm0 v, zero_smul]
          let yp : ℕ →₀ ℝ := ∑ v : τ', (Sp⁻¹ * cp v) • v.1
          have hyp_w : ∑ v : τ', Sp⁻¹ * cp v = 1 := by
            rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hSp0
          have hypL : yp ∈ Lset := by
            refine Set.mem_iUnion₂.mpr ⟨τ', hτ', Finset.mem_convexHull'.mpr
              ⟨fun u => if hu : u ∈ τ' then Sp⁻¹ * cp ⟨u, hu⟩ else 0, ?_, ?_, ?_⟩⟩
            · intro u hu; dsimp only; rw [dif_pos hu]; exact mul_nonneg (inv_nonneg.mpr hSppos.le) (hcp_nn _)
            · rw [← Finset.sum_attach τ']
              exact (Finset.sum_congr rfl fun v _ => by rw [dif_pos v.2]).trans hyp_w
            · rw [← Finset.sum_attach τ']
              exact Finset.sum_congr rfl fun v _ => by dsimp only; rw [dif_pos v.2]
          have hL0yp : L0 yp = 0 := by
            have h1 : yp - p = ∑ v : τ', (Sp⁻¹ * cp v) • (v.1 - p) := by
              dsimp only [yp]
              simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hyp_w, one_smul]
            rw [← hL0_lin yp, h1, map_sum]
            simp only [map_smul, hL0_lin, mul_smul, ← Finset.smul_sum, hsum_p0, smul_zero]
          exact hL0_ne_zero yp hypL hL0yp
        · have hSmpos : 0 < Sm := lt_of_le_of_ne hSm_nn (Ne.symm hSm0)
          let yp : ℕ →₀ ℝ := ∑ v : τ', (Sp⁻¹ * cp v) • v.1
          let ym : ℕ →₀ ℝ := ∑ v : τ', (Sm⁻¹ * cm v) • v.1
          have hyp_w : ∑ v : τ', Sp⁻¹ * cp v = 1 := by
            rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hSp0
          have hym_w : ∑ v : τ', Sm⁻¹ * cm v = 1 := by
            rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hSm0
          have hypL : yp ∈ Lset := by
            refine Set.mem_iUnion₂.mpr ⟨τ', hτ', Finset.mem_convexHull'.mpr
              ⟨fun u => if hu : u ∈ τ' then Sp⁻¹ * cp ⟨u, hu⟩ else 0, ?_, ?_, ?_⟩⟩
            · intro u hu; dsimp only; rw [dif_pos hu]; exact mul_nonneg (inv_nonneg.mpr hSppos.le) (hcp_nn _)
            · rw [← Finset.sum_attach τ']
              exact (Finset.sum_congr rfl fun v _ => by rw [dif_pos v.2]).trans hyp_w
            · rw [← Finset.sum_attach τ']
              exact Finset.sum_congr rfl fun v _ => by dsimp only; rw [dif_pos v.2]
          have hymL : ym ∈ Lset := by
            refine Set.mem_iUnion₂.mpr ⟨τ', hτ', Finset.mem_convexHull'.mpr
              ⟨fun u => if hu : u ∈ τ' then Sm⁻¹ * cm ⟨u, hu⟩ else 0, ?_, ?_, ?_⟩⟩
            · intro u hu; dsimp only; rw [dif_pos hu]; exact mul_nonneg (inv_nonneg.mpr hSmpos.le) (hcm_nn _)
            · rw [← Finset.sum_attach τ']
              exact (Finset.sum_congr rfl fun v _ => by rw [dif_pos v.2]).trans hym_w
            · rw [← Finset.sum_attach τ']
              exact Finset.sum_congr rfl fun v _ => by dsimp only; rw [dif_pos v.2]
          have hL0yp : Sp • L0 yp = ∑ v : τ', cp v • L0 v.1 := by
            have h1 : yp - p = ∑ v : τ', (Sp⁻¹ * cp v) • (v.1 - p) := by
              dsimp only [yp]
              simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hyp_w, one_smul]
            rw [← hL0_lin yp, h1, map_sum, Finset.smul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [map_smul, hL0_lin, smul_smul, ← mul_assoc, mul_inv_cancel₀ hSp0, one_mul]
          have hL0ym : Sm • L0 ym = ∑ v : τ', cm v • L0 v.1 := by
            have h1 : ym - p = ∑ v : τ', (Sm⁻¹ * cm v) • (v.1 - p) := by
              dsimp only [ym]
              simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hym_w, one_smul]
            rw [← hL0_lin ym, h1, map_sum, Finset.smul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [map_smul, hL0_lin, smul_smul, ← mul_assoc, mul_inv_cancel₀ hSm0, one_mul]
          have ⟨hSeq, hyeq⟩ := hray_uniq yp hypL ym hymL Sp Sm hSppos hSmpos
            (hL0yp.trans (heq_pm.trans hL0ym.symm))
          refine ⟨hSeq, ?_⟩
          have hind := (affineIndependent_iff_of_fintype ℝ (fun v : τ' => (v : ℕ →₀ ℝ))).mp
            (gt.K.indep (hlink_face τ' hτ'))
          have hdiff0 : ∑ v : τ', (Sp⁻¹ * cp v - Sm⁻¹ * cm v) = 0 := by
            rw [Finset.sum_sub_distrib, hyp_w, hym_w, sub_self]
          have hdiffv : Finset.univ.weightedVSub (fun v : τ' => (v : ℕ →₀ ℝ))
              (fun v => Sp⁻¹ * cp v - Sm⁻¹ * cm v) = 0 := by
            rw [Finset.weightedVSub_eq_linear_combination (Finset.univ : Finset τ') hdiff0]
            simp only [sub_smul, Finset.sum_sub_distrib]
            exact sub_eq_zero.mpr hyeq
          intro v
          have h0 := hind (fun u => Sp⁻¹ * cp u - Sm⁻¹ * cm u) hdiff0 hdiffv v
          rw [hSeq] at h0
          have : Sm⁻¹ * cp v = Sm⁻¹ * cm v := sub_eq_zero.mp h0
          exact mul_left_cancel₀ (inv_ne_zero hSm0) this
    intro v
    rw [hc_eq v, hSp_eq_Sm.2 v, sub_self]
  exact ⟨{
    M0 := M0
    D := D
    D_eq := rfl
    star_sub_sublevel := hstar_sublevel
    p := p
    x0 := x0
    x0_mem := hx0_mem
    Φ_x0 := hx0_eq
    p_vanish := hp_vanish
    linkBdryFaces := linkBdryFaces
    Lset := Lset
    Lset_eq := rfl
    Lset_vanish := hLset_vanish
    Lset_not_star := hLset_not_star
    cone_mem := hcone_mem
    cone_exists := hcone_exists
    L0 := L0
    L0_lin := hL0_lin
    L0_ne_zero := hL0_ne_zero
    ray_uniq := hray_uniq
    rayScale := rayScale
    rayPoint := rayPoint
    ray_spec := hray_spec
    L0_linIndep := hL0_linIndep
  }⟩

/-- Construct a `MatchingConeTriangulation` for any face `τ₀ ∈ gt.K.faces`. -/
lemma exists_matchingConeTriangulation {n : ℕ} {X : Type*} [TopologicalSpace X]
    [T2Space X] [ChartedSpace (Fin n → ℝ) X] {emb : ProperPLEmbedding n X}
    (gt : GlobalTriangulation emb) {τ₀ : Finset (ℕ →₀ ℝ)} (hτ₀ : τ₀ ∈ gt.K.faces) :
    Nonempty (MatchingConeTriangulation gt τ₀) := by
  classical
  obtain ⟨scd⟩ := exists_starConeData gt hτ₀
  let M0 := scd.M0
  let D := scd.D
  let p := scd.p
  let x0 := scd.x0
  let linkBdryFaces := scd.linkBdryFaces
  let Lset := scd.Lset
  let L0 := scd.L0
  let rayScale := scd.rayScale
  let rayPoint := scd.rayPoint
  have hstar_sublevel := scd.star_sub_sublevel
  have hx0_mem := scd.x0_mem
  have hx0_eq := scd.Φ_x0
  have hp_vanish := scd.p_vanish
  have hLset_eq : Lset = ⋃ τ' ∈ linkBdryFaces, convexHull ℝ (τ' : Set (ℕ →₀ ℝ)) := scd.Lset_eq
  have hLset_vanish := scd.Lset_vanish
  have hLset_not_star := scd.Lset_not_star
  have hcone_mem := scd.cone_mem
  have hcone_exists := scd.cone_exists
  have hL0_lin := scd.L0_lin
  have hL0_ne_zero := scd.L0_ne_zero
  have hray_uniq := scd.ray_uniq
  have hray_spec := scd.ray_spec
  have hL0_linIndep := scd.L0_linIndep
  -- Left inverses for all simplicial cones τ' ∈ linkBdryFaces
  choose gCone hgConeT hgCone_iff using fun τ' : linkBdryFaces =>
    simplicial_cone_exists_leftInverse (hL0_linIndep τ'.1 τ'.2)
  -- Build the finite affine hyperplane arrangement on Fin n → ℝ
  let Idx := Fin n ⊕ Fin n ⊕ Fin n ⊕ (Σ τ' : linkBdryFaces, Fin n) ⊕ (Σ τ' : linkBdryFaces, τ'.1)
  let eIdx : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
  let M : ℕ := Fintype.card Idx
  let funcOfIdx : Idx → (Fin n → ℝ) →ᵃ[ℝ] ℝ := fun a =>
    match a with
    | Sum.inl i => (LinearMap.proj (R := ℝ) i).toAffineMap
    | Sum.inr (Sum.inl i) =>
        (LinearMap.proj (R := ℝ) i).toAffineMap - AffineMap.const ℝ (Fin n → ℝ) 1
    | Sum.inr (Sum.inr (Sum.inl i)) =>
        (LinearMap.proj (R := ℝ) i).toAffineMap + AffineMap.const ℝ (Fin n → ℝ) 1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨τ', j⟩))) =>
        ({ toFun := fun u => (∑ w : τ'.1, gCone τ' u w • L0 w.1) j - u j
           map_add' := fun u₁ u₂ => by
             simp only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib, Finset.sum_apply,
               Pi.smul_apply]; ring
           map_smul' := fun r u => by
             simp only [map_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, RingHom.id_apply]
             rw [mul_sub, Finset.mul_sum]
             congr 1
             exact Finset.sum_congr rfl fun _ _ => by ring } : (Fin n → ℝ) →ₗ[ℝ] ℝ).toAffineMap
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨τ', w⟩))) =>
        ((LinearMap.proj (R := ℝ) w).comp (gCone τ')).toAffineMap
  let Lcube : Fin M → (Fin n → ℝ) →ᵃ[ℝ] ℝ := fun a => funcOfIdx (eIdx.symm a)
  have hLcube_coord : ∀ (i : Fin n) (u : Fin n → ℝ), Lcube (eIdx (Sum.inl i)) u = u i := by
    intro i u
    simp only [Lcube, Equiv.symm_apply_apply, funcOfIdx, LinearMap.coe_toAffineMap,
      LinearMap.proj_apply]
  have hLcube_upper : ∀ (i : Fin n) (u : Fin n → ℝ),
      Lcube (eIdx (Sum.inr (Sum.inl i))) u = u i - 1 := by
    intro i u
    simp only [Lcube, Equiv.symm_apply_apply, funcOfIdx, AffineMap.coe_sub, Pi.sub_apply,
      LinearMap.coe_toAffineMap, LinearMap.proj_apply, AffineMap.const_apply]
  have hLcube_lower : ∀ (i : Fin n) (u : Fin n → ℝ),
      Lcube (eIdx (Sum.inr (Sum.inr (Sum.inl i)))) u = u i + 1 := by
    intro i u
    simp only [Lcube, Equiv.symm_apply_apply, funcOfIdx, AffineMap.coe_add, Pi.add_apply,
      LinearMap.coe_toAffineMap, LinearMap.proj_apply, AffineMap.const_apply]
  have hLcube_coneEq : ∀ (τ' : linkBdryFaces) (j : Fin n) (u : Fin n → ℝ),
      Lcube (eIdx (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨τ', j⟩))))) u =
        (∑ w : τ'.1, gCone τ' u w • L0 w.1) j - u j := by
    intro τ' j u
    simp only [Lcube, Equiv.symm_apply_apply, funcOfIdx, LinearMap.coe_toAffineMap,
      LinearMap.coe_mk, AddHom.coe_mk]
  have hLcube_conePos : ∀ (τ' : linkBdryFaces) (w : τ'.1) (u : Fin n → ℝ),
      Lcube (eIdx (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨τ', w⟩))))) u = gCone τ' u w := by
    intro τ' w u
    simp only [Lcube, Equiv.symm_apply_apply, funcOfIdx, LinearMap.coe_toAffineMap,
      LinearMap.comp_apply, LinearMap.proj_apply]
  let Tcube : Set (Fin n → ℝ) := {u : Fin n → ℝ | ‖u‖ = 1}
  -- Verify hypotheses of barycentric_sign_covering for (Lcube, Set.univ, Tcube)
  have hsep : ∀ x ∈ (Set.univ : Set (Fin n → ℝ)), ∀ y ∈ (Set.univ : Set (Fin n → ℝ)),
      (∀ a : Fin M, Lcube a x = Lcube a y) → x = y := by
    intro x _ y _ hall
    funext i
    have h := hall (eIdx (Sum.inl i))
    rwa [hLcube_coord, hLcube_coord] at h
  have hbdd : ∃ B : ℝ, ∀ z ∈ Tcube, ∀ a : Fin M, |Lcube a z| ≤ B := by
    have hcomp : IsCompact Tcube := by
      have hsub : Tcube ⊆ Metric.closedBall 0 1 := fun z hz => by
        rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_eq hz
      exact (isCompact_closedBall (0 : Fin n → ℝ) 1).of_isClosed_subset
        (isClosed_eq continuous_norm continuous_const) hsub
    have hba : ∀ a : Fin M, ∃ Ba : ℝ, ∀ z ∈ Tcube, |Lcube a z| ≤ Ba := by
      intro a
      have hcont : Continuous (fun z : Fin n → ℝ => |Lcube a z|) :=
        continuous_abs.comp (AffineMap.continuous_of_finiteDimensional (Lcube a))
      obtain ⟨Ba, hBa⟩ := (hcomp.image hcont).isBounded.subset_closedBall 0
      refine ⟨Ba, fun z hz => ?_⟩
      have := Metric.mem_closedBall.mp (hBa ⟨z, hz, rfl⟩)
      simpa [Real.dist_eq, abs_abs] using this
    choose Ba hBa using hba
    refine ⟨Finset.univ.fold max 0 Ba, fun z hz a =>
      le_trans (hBa a z hz) (le_finset_fold_max Finset.univ 0 Ba (Finset.mem_univ a))⟩
  have hcell : ∀ σ, (openCell Lcube σ ∩ Tcube).Nonempty →
      closedCell Lcube σ ∩ Set.univ ⊆ Tcube := by
    rintro σ ⟨u, hu_op, hu_T⟩ z ⟨hz_cl, _⟩
    have hu_le : ∀ i : Fin n, |u i| ≤ 1 := fun i => by
      have := norm_le_pi_norm u i
      rw [Real.norm_eq_abs, hu_T] at this; exact this
    have hz_le : ∀ i : Fin n, |z i| ≤ 1 := by
      intro i
      have h1u := (mem_openCell_iff.mp hu_op) (eIdx (Sum.inr (Sum.inl i)))
      have h1z := hz_cl (eIdx (Sum.inr (Sum.inl i)))
      have hz_upper : z i ≤ 1 := by
        have hle1 : u i - 1 ≤ 0 := by linarith [(abs_le.mp (hu_le i)).2]
        cases hσ : σ (eIdx (Sum.inr (Sum.inl i))) <;>
          simp only [hσ, hLcube_upper] at h1u h1z <;> linarith
      have h2u := (mem_openCell_iff.mp hu_op) (eIdx (Sum.inr (Sum.inr (Sum.inl i))))
      have h2z := hz_cl (eIdx (Sum.inr (Sum.inr (Sum.inl i))))
      have hz_lower : -1 ≤ z i := by
        have hge1 : 0 ≤ u i + 1 := by linarith [(abs_le.mp (hu_le i)).1]
        cases hσ : σ (eIdx (Sum.inr (Sum.inr (Sum.inl i)))) <;>
          simp only [hσ, hLcube_lower] at h2u h2z <;> linarith
      exact abs_le.mpr ⟨hz_lower, hz_upper⟩
    -- Find i0 where |u i0| = 1
    have hex_i0 : ∃ i0 : Fin n, u i0 = 1 ∨ u i0 = -1 := by
      by_contra hno
      push Not at hno
      have hlt : ∀ i : Fin n, ‖u i‖ < 1 := by
        intro i
        rw [Real.norm_eq_abs]
        have hle := hu_le i
        rcases lt_or_eq_of_le hle with h | h
        · exact h
        · exfalso
          rcases eq_or_eq_neg_of_abs_eq h with h1 | h2
          · exact (hno i).1 h1
          · exact (hno i).2 h2
      have : ‖u‖ < 1 := (pi_norm_lt_iff zero_lt_one).mpr hlt
      linarith [show ‖u‖ = 1 from hu_T]
    obtain ⟨i0, hi0⟩ := hex_i0
    have hz_norm_le : ‖z‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
      rw [Real.norm_eq_abs]; exact hz_le i
    have hz_norm_ge : 1 ≤ ‖z‖ := by
      rcases hi0 with h1 | h2
      · have h1u := (mem_openCell_iff.mp hu_op) (eIdx (Sum.inr (Sum.inl i0)))
        have h1z := hz_cl (eIdx (Sum.inr (Sum.inl i0)))
        have hzeq : z i0 = 1 := by
          cases hσ : σ (eIdx (Sum.inr (Sum.inl i0))) <;>
            simp only [hσ, hLcube_upper, h1] at h1u h1z <;> linarith
        have := norm_le_pi_norm z i0
        rw [hzeq, Real.norm_eq_abs, abs_one] at this; exact this
      · have h2u := (mem_openCell_iff.mp hu_op) (eIdx (Sum.inr (Sum.inr (Sum.inl i0))))
        have h2z := hz_cl (eIdx (Sum.inr (Sum.inr (Sum.inl i0))))
        have hzeq : z i0 = -1 := by
          cases hσ : σ (eIdx (Sum.inr (Sum.inr (Sum.inl i0)))) <;>
            simp only [hσ, hLcube_lower, h2] at h2u h2z <;> linarith
        have := norm_le_pi_norm z i0
        rw [hzeq, Real.norm_eq_abs, abs_neg, abs_one] at this; exact this
    exact le_antisymm hz_norm_le hz_norm_ge
  -- Define validCube, q, v, chains
  let valid : Finset (Fin M → Ordering) :=
    Finset.univ.filter fun σ => (openCell Lcube σ ∩ Tcube).Nonempty
  let q : (Fin M → Ordering) → (Fin n → ℝ) := fun σ =>
    if h : (openCell Lcube σ ∩ Tcube).Nonempty then h.choose else 0
  have hq_spec : ∀ σ ∈ valid, q σ ∈ openCell Lcube σ ∩ Tcube := by
    intro σ hσ
    have hne : (openCell Lcube σ ∩ Tcube).Nonempty := (Finset.mem_filter.mp hσ).2
    dsimp only [q]; rw [dif_pos hne]; exact hne.choose_spec
  have hq_ne0 : ∀ σ ∈ valid, q σ ≠ 0 := by
    intro σ hσ h0
    have h1 : ‖q σ‖ = 1 := (hq_spec σ hσ).2
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  let v : (Fin M → Ordering) → (ℕ →₀ ℝ) := fun σ => rayPoint (q σ)
  have hv_spec : ∀ σ ∈ valid, 0 < rayScale (q σ) ∧ v σ ∈ Lset ∧
      rayScale (q σ) • L0 (v σ) = q σ := fun σ hσ =>
    hray_spec (q σ) (hq_ne0 σ hσ)
  let chains : Finset (Finset (Fin M → Ordering)) :=
    valid.powerset.filter fun C => C.Nonempty ∧ IsSignChain C
  have hchains_spec : ∀ C ∈ chains, C.Nonempty ∧ IsSignChain C ∧ ∀ σ ∈ C, σ ∈ valid := by
    intro C hC
    have hf := Finset.mem_filter.mp hC
    exact ⟨hf.2.1, hf.2.2, fun σ hσ => Finset.mem_powerset.mp hf.1 hσ⟩
  have hchains_down : ∀ C ∈ chains, ∀ C' ⊆ C, C'.Nonempty → C' ∈ chains := by
    intro C hC C' hsub hne'
    have ⟨_, hch, hval⟩ := hchains_spec C hC
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun σ hσ => hval σ (hsub hσ),
      hne', fun a ha b hb => hch a (hsub ha) b (hsub hb)⟩
  -- Common cube face for every chain C ∈ chains
  have hchain_face : ∀ C ∈ chains, ∃ (i0 : Fin n) (sgn : ℝ),
      (sgn = 1 ∨ sgn = -1) ∧ ∀ σ ∈ C, q σ i0 = sgn := by
    intro C hC
    obtain ⟨hne, hch, hval⟩ := hchains_spec C hC
    obtain ⟨σm, hσmC, hmax⟩ := hch.exists_max hne
    have hm_spec := hq_spec σm (hval σm hσmC)
    have hm_le : ∀ i : Fin n, |q σm i| ≤ 1 := fun i => by
      have := norm_le_pi_norm (q σm) i
      rw [Real.norm_eq_abs, hm_spec.2] at this; exact this
    have hex_i0 : ∃ i0 : Fin n, q σm i0 = 1 ∨ q σm i0 = -1 := by
      by_contra hno; push Not at hno
      have hlt : ∀ i, ‖q σm i‖ < 1 := fun i => by
        rw [Real.norm_eq_abs]
        rcases lt_or_eq_of_le (hm_le i) with h | h
        · exact h
        · exfalso; rcases eq_or_eq_neg_of_abs_eq h with h1 | h2
          · exact (hno i).1 h1
          · exact (hno i).2 h2
      have : ‖q σm‖ < 1 := (pi_norm_lt_iff zero_lt_one).mpr hlt
      linarith [show ‖q σm‖ = 1 from hm_spec.2]
    obtain ⟨i0, hi0⟩ := hex_i0
    rcases hi0 with h1 | h2
    · refine ⟨i0, 1, Or.inl rfl, fun σ hσ => ?_⟩
      have hcl : q σ ∈ closedCell Lcube σm :=
        closedCell_mono (hmax σ hσ) (mem_closedCell_of_mem_openCell (hq_spec σ (hval σ hσ)).1)
      have h1m := (mem_openCell_iff.mp hm_spec.1) (eIdx (Sum.inr (Sum.inl i0)))
      have h1s := hcl (eIdx (Sum.inr (Sum.inl i0)))
      cases hσa : σm (eIdx (Sum.inr (Sum.inl i0))) <;>
        simp only [hσa, hLcube_upper, h1] at h1m h1s <;> linarith
    · refine ⟨i0, -1, Or.inr rfl, fun σ hσ => ?_⟩
      have hcl : q σ ∈ closedCell Lcube σm :=
        closedCell_mono (hmax σ hσ) (mem_closedCell_of_mem_openCell (hq_spec σ (hval σ hσ)).1)
      have h2m := (mem_openCell_iff.mp hm_spec.1) (eIdx (Sum.inr (Sum.inr (Sum.inl i0))))
      have h2s := hcl (eIdx (Sum.inr (Sum.inr (Sum.inl i0))))
      cases hσa : σm (eIdx (Sum.inr (Sum.inr (Sum.inl i0)))) <;>
        simp only [hσa, hLcube_lower, h2] at h2m h2s <;> linarith
  -- q_norm_sum
  have hq_norm_sum : ∀ C ∈ chains, ∀ x : (Fin M → Ordering) → ℝ, (∀ σ ∈ C, 0 ≤ x σ) →
      ‖∑ σ ∈ C, x σ • q σ‖ = ∑ σ ∈ C, x σ := by
    intro C hC x hxnn
    obtain ⟨_, _, hval⟩ := hchains_spec C hC
    obtain ⟨i0, sgn, hsgn, hface⟩ := hchain_face C hC
    have hSnn : 0 ≤ ∑ σ ∈ C, x σ := Finset.sum_nonneg hxnn
    have hle : ‖∑ σ ∈ C, x σ • q σ‖ ≤ ∑ σ ∈ C, x σ := by
      refine (pi_norm_le_iff_of_nonneg hSnn).mpr fun j => ?_
      rw [Real.norm_eq_abs, Finset.sum_apply]
      calc |∑ σ ∈ C, (x σ • q σ) j| ≤ ∑ σ ∈ C, |(x σ • q σ) j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ σ ∈ C, x σ := Finset.sum_le_sum fun σ hσ => by
            rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (hxnn σ hσ)]
            have hqle : |q σ j| ≤ 1 := by
              have := norm_le_pi_norm (q σ) j
              rw [Real.norm_eq_abs, (hq_spec σ (hval σ hσ)).2] at this; exact this
            calc x σ * |q σ j| ≤ x σ * 1 := mul_le_mul_of_nonneg_left hqle (hxnn σ hσ)
              _ = x σ := mul_one _
    have hge : ∑ σ ∈ C, x σ ≤ ‖∑ σ ∈ C, x σ • q σ‖ := by
      have h1 := norm_le_pi_norm (∑ σ ∈ C, x σ • q σ) i0
      rw [Real.norm_eq_abs, Finset.sum_apply] at h1
      have hval_i0 : ∑ σ ∈ C, (x σ • q σ) i0 = sgn * ∑ σ ∈ C, x σ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun σ hσ => by
          rw [Pi.smul_apply, smul_eq_mul, hface σ hσ, mul_comm]
      rw [hval_i0, abs_mul, abs_of_nonneg hSnn] at h1
      have habs_sgn : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      rwa [habs_sgn, one_mul] at h1
    exact le_antisymm hle hge
  -- Linear independence of q on every chain
  have hq_linIndep : ∀ C ∈ chains, LinearIndependent ℝ (fun σ : C => q σ) := by
    intro C hC
    obtain ⟨_, hch, hval⟩ := hchains_spec C hC
    obtain ⟨i0, sgn, hsgn, hface⟩ := hchain_face C hC
    have haff := affineIndependent_of_signChain hch (fun σ hσ => (hq_spec σ (hval σ hσ)).1)
    have hq_inj : Set.InjOn q (C : Set (Fin M → Ordering)) := fun a ha b hb heq =>
      (hq_spec a (hval a ha)).1.symm.trans (heq ▸ (hq_spec b (hval b hb)).1)
    rw [Fintype.linearIndependent_iff]
    intro w hwsum
    have hw0 : ∑ σ : C, w σ = 0 := by
      have hcoord := congr_fun hwsum i0
      rw [Finset.sum_apply, Pi.zero_apply] at hcoord
      have h1 : ∑ σ : C, (w σ • q σ.1) i0 = sgn * ∑ σ : C, w σ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun σ _ => by
          rw [Pi.smul_apply, smul_eq_mul, hface σ.1 σ.2, mul_comm]
      rw [h1] at hcoord
      have hsgn_ne : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
      exact (mul_eq_zero.mp hcoord).resolve_left hsgn_ne
    -- Transport through affine independence of C.image q
    let w' : C.image q → ℝ := fun u =>
      let σ := (Finset.mem_image.mp u.2).choose
      let hσ := (Finset.mem_image.mp u.2).choose_spec.1
      w ⟨σ, hσ⟩
    have hw'_eq : ∀ σ : C, w' ⟨q σ.1, Finset.mem_image_of_mem q σ.2⟩ = w σ := by
      intro σ
      dsimp only [w']
      have hspec := (Finset.mem_image.mp (Finset.mem_image_of_mem q σ.2)).choose_spec
      congr 1
      exact Subtype.ext (hq_inj hspec.1 σ.2 hspec.2)
    have hsum_w' : ∑ u : C.image q, w' u = 0 := by
      have h1 : ∑ u : C.image q, w' u = ∑ u ∈ C.image q, if hu : u ∈ C.image q then w' ⟨u, hu⟩ else 0 := by
        rw [← Finset.sum_attach (C.image q)]
        exact Finset.sum_congr rfl fun u _ => by rw [dif_pos u.2]
      rw [h1, Finset.sum_image (fun a ha b hb h => hq_inj ha hb h)]
      rw [← Finset.sum_attach C]
      have h2 : ∑ σ : C, (if hu : q σ.1 ∈ C.image q then w' ⟨q σ.1, hu⟩ else 0) = ∑ σ : C, w σ :=
        Finset.sum_congr rfl fun σ _ => by
          rw [dif_pos (Finset.mem_image_of_mem q σ.2), hw'_eq σ]
      exact h2.trans hw0
    have hvec_w' : Finset.univ.weightedVSub (fun u : C.image q => (u : Fin n → ℝ)) w' = 0 := by
      rw [Finset.weightedVSub_eq_linear_combination (Finset.univ : Finset (C.image q)) hsum_w']
      have h1 : ∑ u : C.image q, w' u • (u : Fin n → ℝ) =
          ∑ u ∈ C.image q, (if hu : u ∈ C.image q then w' ⟨u, hu⟩ else 0) • u := by
        rw [← Finset.sum_attach (C.image q)]
        exact Finset.sum_congr rfl fun u _ => by rw [dif_pos u.2]
      rw [h1, Finset.sum_image (fun a ha b hb h => hq_inj ha hb h)]
      rw [← Finset.sum_attach C]
      have h2 : ∑ σ : C, (if hu : q σ.1 ∈ C.image q then w' ⟨q σ.1, hu⟩ else 0) • q σ.1 =
          ∑ σ : C, w σ • q σ.1 :=
        Finset.sum_congr rfl fun σ _ => by
          rw [dif_pos (Finset.mem_image_of_mem q σ.2), hw'_eq σ]
      exact h2.trans hwsum
    have hall0 := (affineIndependent_iff_of_fintype ℝ (fun u : C.image q => (u : Fin n → ℝ))).mp
      haff w' hsum_w' hvec_w'
    intro σ
    rw [← hw'_eq σ]
    exact hall0 ⟨q σ.1, Finset.mem_image_of_mem q σ.2⟩
  -- Linear independence of v - p on every chain
  have hv_linIndep : ∀ C ∈ chains, LinearIndependent ℝ (fun σ : C => v σ - p) := by
    intro C hC
    obtain ⟨_, _, hval⟩ := hchains_spec C hC
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have hL0a : ∑ σ : C, (a σ * (rayScale (q σ.1))⁻¹) • q σ.1 = 0 := by
      have h1 : L0.linear (∑ σ : C, a σ • (v σ.1 - p)) = 0 := by rw [ha, map_zero]
      rw [map_sum] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hvs := hv_spec σ.1 (hval σ.1 σ.2)
      have hq_eq : (rayScale (q σ.1))⁻¹ • q σ.1 = L0 (v σ.1) := by
        calc (rayScale (q σ.1))⁻¹ • q σ.1
            = (rayScale (q σ.1))⁻¹ • (rayScale (q σ.1) • L0 (v σ.1)) := by rw [hvs.2.2]
          _ = L0 (v σ.1) := by rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hvs.1), one_smul]
      rw [map_smul, hL0_lin, mul_smul, hq_eq]
    have hall := (Fintype.linearIndependent_iff.mp (hq_linIndep C hC))
      (fun σ : C => a σ * (rayScale (q σ.1))⁻¹) hL0a
    intro σ
    exact (mul_eq_zero.mp (hall σ)).resolve_right (inv_ne_zero (ne_of_gt (hv_spec σ.1 (hval σ.1 σ.2)).1))
  -- Common link boundary simplex τ' ∈ linkBdryFaces for every chain C ∈ chains
  have hchain_bdry : ∀ C ∈ chains, ∃ τ' ∈ linkBdryFaces, ∀ σ ∈ C, v σ ∈ convexHull ℝ (τ' : Set (ℕ →₀ ℝ)) := by
    intro C hC
    obtain ⟨hne, hch, hval⟩ := hchains_spec C hC
    obtain ⟨σm, hσmC, hmax⟩ := hch.exists_max hne
    have hvmL : v σm ∈ Lset := (hv_spec σm (hval σm hσmC)).2.1
    rw [hLset_eq] at hvmL
    obtain ⟨τ', hτ', hvm_hull⟩ := Set.mem_iUnion₂.mp hvmL
    refine ⟨τ', hτ', fun σ hσ => ?_⟩
    -- Show q σm ∈ Cone(τ'), hence q σ ∈ Cone(τ'), hence v σ ∈ convexHull ↑τ'
    have hqm_cone : ∃ c : τ' → ℝ, (∀ w, 0 ≤ c w) ∧ ∑ w : τ', c w • L0 w.1 = q σm := by
      obtain ⟨w', hw'nn, hw's, hw'sum⟩ := Finset.mem_convexHull'.mp hvm_hull
      have hrm := (hv_spec σm (hval σm hσmC)).1
      refine ⟨fun w => rayScale (q σm) * w' w.1,
        fun w => mul_nonneg hrm.le (hw'nn w.1 w.2), ?_⟩
      have h1 : v σm - p = ∑ w : τ', w' w.1 • (w.1 - p) := by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
        have hs1 : ∑ w : τ', w' w.1 = ∑ u ∈ τ', w' u := Finset.sum_attach τ' w'
        have hs2 : ∑ w : τ', w' w.1 • w.1 = ∑ u ∈ τ', w' u • u :=
          Finset.sum_attach τ' (fun u => w' u • u)
        rw [hs1, hw's, one_smul, hs2, hw'sum]
      calc ∑ w : τ', (rayScale (q σm) * w' w.1) • L0 w.1
          = rayScale (q σm) • L0.linear (∑ w : τ', w' w.1 • (w.1 - p)) := by
            rw [map_sum, Finset.smul_sum]
            exact Finset.sum_congr rfl fun w _ => by rw [map_smul, hL0_lin, mul_smul]
        _ = rayScale (q σm) • L0 (v σm) := by rw [← h1, hL0_lin]
        _ = q σm := (hv_spec σm (hval σm hσmC)).2.2
    have ⟨hqm_eq, hqm_nn⟩ := (hgCone_iff ⟨τ', hτ'⟩ (q σm)).mp hqm_cone
    have hcl : q σ ∈ closedCell Lcube σm :=
      closedCell_mono (hmax σ hσ) (mem_closedCell_of_mem_openCell (hq_spec σ (hval σ hσ)).1)
    have hq_eq : ∑ w : τ', gCone ⟨τ', hτ'⟩ (q σ) w • L0 w.1 = q σ := by
      funext j
      have hm_op := (mem_openCell_iff.mp (hq_spec σm (hval σm hσmC)).1)
        (eIdx (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨⟨τ', hτ'⟩, j⟩)))))
      have hs_cl := hcl (eIdx (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨⟨τ', hτ'⟩, j⟩)))))
      have hqm_j := congr_fun hqm_eq j
      cases hσa : σm (eIdx (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨⟨τ', hτ'⟩, j⟩))))) <;>
        simp only [hσa, hLcube_coneEq] at hm_op hs_cl <;> linarith
    have hq_nn : ∀ w : τ', 0 ≤ gCone ⟨τ', hτ'⟩ (q σ) w := by
      intro w
      have hm_op := (mem_openCell_iff.mp (hq_spec σm (hval σm hσmC)).1)
        (eIdx (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨⟨τ', hτ'⟩, w⟩)))))
      have hs_cl := hcl (eIdx (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨⟨τ', hτ'⟩, w⟩)))))
      have hm0 := hqm_nn w
      cases hσa : σm (eIdx (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨⟨τ', hτ'⟩, w⟩))))) <;>
        simp only [hσa, hLcube_conePos] at hm_op hs_cl <;> linarith
    let c := gCone ⟨τ', hτ'⟩ (q σ)
    let S : ℝ := ∑ w : τ', c w
    have hSpos : 0 < S := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun w _ => hq_nn w) (fun h0 => hq_ne0 σ (hval σ hσ) ?_)
      have hc0 : ∀ w : τ', c w = 0 := fun w =>
        (Finset.sum_eq_zero_iff_of_nonneg fun u _ => hq_nn u).mp h0.symm w (Finset.mem_univ w)
      rw [← hq_eq]
      exact Finset.sum_eq_zero fun w _ => by
        rw [show (gCone ⟨τ', hτ'⟩) (q σ) w = 0 from hc0 w, zero_smul]
    let y : ℕ →₀ ℝ := ∑ w : τ', (S⁻¹ * c w) • w.1
    have hy_wsum : ∑ w : τ', S⁻¹ * c w = 1 := by
      rw [← Finset.mul_sum]; exact inv_mul_cancel₀ (ne_of_gt hSpos)
    have hy_hull : y ∈ convexHull ℝ (τ' : Set (ℕ →₀ ℝ)) := by
      refine Finset.mem_convexHull'.mpr
        ⟨fun u => if hu : u ∈ τ' then S⁻¹ * c ⟨u, hu⟩ else 0, ?_, ?_, ?_⟩
      · intro u hu; dsimp only; rw [dif_pos hu]; exact mul_nonneg (inv_nonneg.mpr hSpos.le) (hq_nn _)
      · rw [← Finset.sum_attach τ']
        exact (Finset.sum_congr rfl fun v _ => by rw [dif_pos v.2]).trans hy_wsum
      · rw [← Finset.sum_attach τ']
        exact Finset.sum_congr rfl fun v _ => by dsimp only; rw [dif_pos v.2]
    have hyL : y ∈ Lset := hLset_eq.symm ▸ Set.mem_iUnion₂.mpr ⟨τ', hτ', hy_hull⟩
    have hSL0y : S • L0 y = q σ := by
      have h1 : y - p = ∑ w : τ', (S⁻¹ * c w) • (w.1 - p) := by
        dsimp only [y]
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hy_wsum, one_smul]
      rw [← hL0_lin y, h1, map_sum, Finset.smul_sum]
      have h2 : ∑ w : τ', S • L0.linear ((S⁻¹ * c w) • (w.1 - p)) = ∑ w : τ', c w • L0 w.1 :=
        Finset.sum_congr rfl fun w _ => by
          rw [map_smul, hL0_lin, smul_smul, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hSpos), one_mul]
      rw [h2, hq_eq]
    have hvs := hv_spec σ (hval σ hσ)
    have hveq : y = v σ := (hray_uniq y hyL (v σ) hvs.2.1 S (rayScale (q σ)) hSpos hvs.1
      (hSL0y.trans hvs.2.2.symm)).2
    exact hveq ▸ hy_hull
  -- Covering and uniqueness in ℝ^n \ {0}
  have hrn_cover : ∀ u : Fin n → ℝ, u ≠ 0 → ∃ C ∈ chains, ∃ x : (Fin M → Ordering) → ℝ,
      (∀ σ ∈ C, 0 < x σ) ∧ ∑ σ ∈ C, x σ • q σ = u := by
    intro u hu
    have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let uhat : Fin n → ℝ := ‖u‖⁻¹ • u
    have huhat_T : uhat ∈ Tcube := by
      change ‖‖u‖⁻¹ • u‖ = 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hunorm.le), inv_mul_cancel₀ (ne_of_gt hunorm)]
    obtain ⟨C, hCne, hCch, hCval, _, huhat_hull⟩ := barycentric_sign_covering
      (fun _ _ => Set.mem_univ _) (fun _ _ _ _ _ => Set.mem_univ _) hsep hbdd hcell q
      (fun σ hne => hq_spec σ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)) uhat huhat_T
    obtain ⟨w, hwnn, hws, hwsum⟩ := Finset.mem_convexHull'.mp huhat_hull
    have hq_inj : Set.InjOn q (C : Set (Fin M → Ordering)) := fun a ha b hb heq =>
      (hq_spec a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCval a ha⟩)).1.symm.trans
        (heq ▸ (hq_spec b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCval b hb⟩)).1)
    let x : (Fin M → Ordering) → ℝ := fun σ => ‖u‖ * w (q σ)
    have hsum_full : ∑ σ ∈ C, x σ • q σ = u := by
      have h1 : ∑ σ ∈ C, w (q σ) • q σ = uhat := by
        rw [← Finset.sum_image (f := fun z => w z • z) (g := q) (s := C) (fun a ha b hb h => hq_inj ha hb h)]
        exact hwsum
      have h2 : ∑ σ ∈ C, x σ • q σ = ‖u‖ • ∑ σ ∈ C, w (q σ) • q σ := by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun σ _ => mul_smul _ _ _
      rw [h2, h1]; dsimp only [uhat]
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hunorm), one_smul]
    let C' := C.filter (fun σ => 0 < x σ)
    have hsub' : C' ⊆ C := Finset.filter_subset _ C
    have hsum' : ∑ σ ∈ C', x σ • q σ = u := by
      rw [← hsum_full]
      refine Finset.sum_subset hsub' fun σ hσ hσ' => ?_
      have hle : ¬ 0 < x σ := fun hp => hσ' (Finset.mem_filter.mpr ⟨hσ, hp⟩)
      have hxnn : 0 ≤ x σ := mul_nonneg hunorm.le (hwnn (q σ) (Finset.mem_image_of_mem q hσ))
      have h0 : x σ = 0 := le_antisymm (not_lt.mp hle) hxnn
      rw [h0, zero_smul]
    have hne' : C'.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum'
      exact hu hsum'.symm
    have hC_in : C ∈ chains := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr fun σ hσ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCval σ hσ⟩,
       hCne, hCch⟩
    exact ⟨C', hchains_down C hC_in C' hsub' hne', x, fun σ hσ => (Finset.mem_filter.mp hσ).2, hsum'⟩
  have hrn_unique : ∀ C₁ ∈ chains, ∀ C₂ ∈ chains, ∀ x₁ x₂ : (Fin M → Ordering) → ℝ,
      (∀ σ ∈ C₁, 0 < x₁ σ) → (∀ σ ∈ C₂, 0 < x₂ σ) →
      ∑ σ ∈ C₁, x₁ σ • q σ = ∑ σ ∈ C₂, x₂ σ • q σ →
      C₁ = C₂ ∧ ∀ σ ∈ C₁, x₁ σ = x₂ σ := by
    intro C₁ hC₁ C₂ hC₂ x₁ x₂ hx₁p hx₂p hsum
    obtain ⟨hne₁, hch₁, hval₁⟩ := hchains_spec C₁ hC₁
    obtain ⟨hne₂, hch₂, hval₂⟩ := hchains_spec C₂ hC₂
    have hS1_eq : ∑ σ ∈ C₁, x₁ σ = ‖∑ σ ∈ C₁, x₁ σ • q σ‖ :=
      (hq_norm_sum C₁ hC₁ x₁ fun σ hσ => (hx₁p σ hσ).le).symm
    have hS2_eq : ∑ σ ∈ C₂, x₂ σ = ‖∑ σ ∈ C₂, x₂ σ • q σ‖ :=
      (hq_norm_sum C₂ hC₂ x₂ fun σ hσ => (hx₂p σ hσ).le).symm
    let S : ℝ := ∑ σ ∈ C₁, x₁ σ
    have hSpos : 0 < S := Finset.sum_pos hx₁p hne₁
    have hS2 : ∑ σ ∈ C₂, x₂ σ = S := by rw [hS2_eq, ← hsum, ← hS1_eq]
    have hw1s : ∑ σ ∈ C₁, S⁻¹ * x₁ σ = 1 := by
      rw [← Finset.mul_sum]; exact inv_mul_cancel₀ (ne_of_gt hSpos)
    have hw2s : ∑ σ ∈ C₂, S⁻¹ * x₂ σ = 1 := by
      rw [← Finset.mul_sum, hS2]; exact inv_mul_cancel₀ (ne_of_gt hSpos)
    have hnorm_sum : ∑ σ ∈ C₁, (S⁻¹ * x₁ σ) • q σ = ∑ σ ∈ C₂, (S⁻¹ * x₂ σ) • q σ := by
      have h1 : ∑ σ ∈ C₁, (S⁻¹ * x₁ σ) • q σ = S⁻¹ • ∑ σ ∈ C₁, x₁ σ • q σ := by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_smul _ _ _
      have h2 : ∑ σ ∈ C₂, (S⁻¹ * x₂ σ) • q σ = S⁻¹ • ∑ σ ∈ C₂, x₂ σ • q σ := by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_smul _ _ _
      rw [h1, h2, hsum]
    have hCeq : C₁ = C₂ := barycentric_sign_unique (C₁.card + C₂.card) le_rfl hne₁ hne₂ hch₁ hch₂
      (fun σ hσ => (hq_spec σ (hval₁ σ hσ)).1) (fun σ hσ => (hq_spec σ (hval₂ σ hσ)).1)
      (fun σ hσ => mul_pos (inv_pos.mpr hSpos) (hx₁p σ hσ)) hw1s
      (fun σ hσ => mul_pos (inv_pos.mpr hSpos) (hx₂p σ hσ)) hw2s hnorm_sum
    refine ⟨hCeq, ?_⟩
    subst hCeq
    have hdiff : ∑ σ : C₁, (x₁ σ.1 - x₂ σ.1) • q σ.1 = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      have h1 : ∑ σ : C₁, x₁ σ.1 • q σ.1 = ∑ σ ∈ C₁, x₁ σ • q σ :=
        Finset.sum_attach C₁ (fun σ => x₁ σ • q σ)
      have h2 : ∑ σ : C₁, x₂ σ.1 • q σ.1 = ∑ σ ∈ C₁, x₂ σ • q σ :=
        Finset.sum_attach C₁ (fun σ => x₂ σ • q σ)
      rw [h1, h2, hsum, sub_self]
    have hall := (Fintype.linearIndependent_iff.mp (hq_linIndep C₁ hC₁))
      (fun σ : C₁ => x₁ σ.1 - x₂ σ.1) hdiff
    intro σ hσ
    exact sub_eq_zero.mp (hall ⟨σ, hσ⟩)
  -- Star membership, non-membership at sum 1, covering, and uniqueness
  have hstar_mem_of_combo : ∀ C ∈ chains, ∀ y : (Fin M → Ordering) → ℝ,
      (∀ σ ∈ C, 0 ≤ y σ) → ∑ σ ∈ C, y σ < 1 →
      p + ∑ σ ∈ C, y σ • (v σ - p) ∈ emb.Φ '' openStarSimplex gt τ₀ := by
    intro C hC y hynn hyslt
    let S : ℝ := ∑ σ ∈ C, y σ
    by_cases hS0 : S = 0
    · have hy0 : ∀ σ ∈ C, y σ = 0 := fun σ hσ =>
        (Finset.sum_eq_zero_iff_of_nonneg hynn).mp hS0 σ hσ
      have hsum0 : ∑ σ ∈ C, y σ • (v σ - p) = 0 :=
        Finset.sum_eq_zero fun σ hσ => by rw [hy0 σ hσ, zero_smul]
      rw [hsum0, add_zero]
      exact ⟨x0, hx0_mem, hx0_eq⟩
    · have hSpos : 0 < S := lt_of_le_of_ne (Finset.sum_nonneg hynn) (Ne.symm hS0)
      obtain ⟨τ', hτ', hC_hull⟩ := hchain_bdry C hC
      let ypt : ℕ →₀ ℝ := ∑ σ ∈ C, (S⁻¹ * y σ) • v σ
      have hypt_w : ∑ σ ∈ C, S⁻¹ * y σ = 1 := by
        rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hS0
      have hypt_hull : ypt ∈ convexHull ℝ (τ' : Set (ℕ →₀ ℝ)) :=
        (convex_convexHull ℝ (τ' : Set (ℕ →₀ ℝ))).sum_mem
          (fun σ hσ => mul_nonneg (inv_nonneg.mpr hSpos.le) (hynn σ hσ)) hypt_w
          (fun σ hσ => hC_hull σ hσ)
      have hyptL : ypt ∈ Lset := hLset_eq.symm ▸ Set.mem_iUnion₂.mpr ⟨τ', hτ', hypt_hull⟩
      have heq : p + ∑ σ ∈ C, y σ • (v σ - p) = (1 - S) • p + S • ypt := by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
        have hSy : S • ypt = ∑ σ ∈ C, y σ • v σ := by
          dsimp only [ypt]; rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun σ _ => by
            rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ hS0, one_mul]
        rw [hSy, sub_smul, one_smul]; abel
      rw [heq]
      exact (hcone_mem ypt hyptL S ⟨hSpos.le, hyslt.le⟩).2.mpr hyslt
  have hstar_notMem_of_sum_one : ∀ C ∈ chains, ∀ y : (Fin M → Ordering) → ℝ,
      (∀ σ ∈ C, 0 ≤ y σ) → ∑ σ ∈ C, y σ = 1 →
      p + ∑ σ ∈ C, y σ • (v σ - p) ∉ emb.Φ '' openStarSimplex gt τ₀ := by
    intro C hC y hynn hys1
    obtain ⟨τ', hτ', hC_hull⟩ := hchain_bdry C hC
    let ypt : ℕ →₀ ℝ := ∑ σ ∈ C, y σ • v σ
    have hypt_hull : ypt ∈ convexHull ℝ (τ' : Set (ℕ →₀ ℝ)) :=
      (convex_convexHull ℝ (τ' : Set (ℕ →₀ ℝ))).sum_mem hynn hys1 (fun σ hσ => hC_hull σ hσ)
    have hyptL : ypt ∈ Lset := hLset_eq.symm ▸ Set.mem_iUnion₂.mpr ⟨τ', hτ', hypt_hull⟩
    have heq : p + ∑ σ ∈ C, y σ • (v σ - p) = ypt := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hys1, one_smul]
      abel
    rw [heq]
    exact hLset_not_star ypt hyptL
  have hstar_cover : ∀ z ∈ emb.Φ '' openStarSimplex gt τ₀, z ≠ p →
      ∃ C ∈ chains, ∃ y : (Fin M → Ordering) → ℝ,
        (∀ σ ∈ C, 0 < y σ) ∧ ∑ σ ∈ C, y σ < 1 ∧ p + ∑ σ ∈ C, y σ • (v σ - p) = z := by
    intro z hz hzp
    obtain ⟨s, ⟨hs0, hs1⟩, ypt, hyptL, hzy⟩ := hcone_exists z hz hzp
    obtain ⟨C, hC, x, hxp, hxsum⟩ := hrn_cover (L0 ypt) (hL0_ne_zero ypt hyptL)
    obtain ⟨hne, _, hval⟩ := hchains_spec C hC
    obtain ⟨τ', hτ', hC_hull⟩ := hchain_bdry C hC
    let d : (Fin M → Ordering) → ℝ := fun σ => x σ * rayScale (q σ)
    have hdp : ∀ σ ∈ C, 0 < d σ := fun σ hσ => mul_pos (hxp σ hσ) (hv_spec σ (hval σ hσ)).1
    let Sd : ℝ := ∑ σ ∈ C, d σ
    have hSdpos : 0 < Sd := Finset.sum_pos hdp hne
    let y0 : ℕ →₀ ℝ := ∑ σ ∈ C, (Sd⁻¹ * d σ) • v σ
    have hy0_w : ∑ σ ∈ C, Sd⁻¹ * d σ = 1 := by
      rw [← Finset.mul_sum]; exact inv_mul_cancel₀ (ne_of_gt hSdpos)
    have hy0_hull : y0 ∈ convexHull ℝ (τ' : Set (ℕ →₀ ℝ)) :=
      (convex_convexHull ℝ (τ' : Set (ℕ →₀ ℝ))).sum_mem
        (fun σ hσ => mul_nonneg (inv_nonneg.mpr hSdpos.le) (hdp σ hσ).le) hy0_w
        (fun σ hσ => hC_hull σ hσ)
    have hy0L : y0 ∈ Lset := hLset_eq.symm ▸ Set.mem_iUnion₂.mpr ⟨τ', hτ', hy0_hull⟩
    have hSdL0 : Sd • L0 y0 = L0 ypt := by
      have h1 : y0 - p = ∑ σ ∈ C, (Sd⁻¹ * d σ) • (v σ - p) := by
        dsimp only [y0]
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hy0_w, one_smul]
      rw [← hL0_lin y0, h1, map_sum, Finset.smul_sum, ← hxsum]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      rw [map_smul, hL0_lin, smul_smul, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hSdpos), one_mul]
      dsimp only [d]
      rw [mul_smul, (hv_spec σ (hval σ hσ)).2.2]
    have hy_eq : y0 = ypt :=
      (hray_uniq y0 hy0L ypt hyptL Sd 1 hSdpos zero_lt_one (by simpa using hSdL0)).2
    let y : (Fin M → Ordering) → ℝ := fun σ => s * (Sd⁻¹ * d σ)
    refine ⟨C, hC, y, fun σ hσ => mul_pos hs0 (mul_pos (inv_pos.mpr hSdpos) (hdp σ hσ)), ?_, ?_⟩
    · dsimp only [y]; rw [← Finset.mul_sum, hy0_w, mul_one]; exact hs1
    · have hsum_y : ∑ σ ∈ C, y σ = s := by dsimp only [y]; rw [← Finset.mul_sum, hy0_w, mul_one]
      have hsum_v : ∑ σ ∈ C, y σ • v σ = s • ypt := by
        rw [← hy_eq]; dsimp only [y0, y]; rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ => mul_smul _ _ _
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_y, hsum_v]
      rw [← hzy, sub_smul, one_smul]; abel
  have hstar_unique : ∀ C₁ ∈ chains, ∀ C₂ ∈ chains, ∀ y₁ y₂ : (Fin M → Ordering) → ℝ,
      (∀ σ ∈ C₁, 0 < y₁ σ) → ∑ σ ∈ C₁, y₁ σ < 1 →
      (∀ σ ∈ C₂, 0 < y₂ σ) → ∑ σ ∈ C₂, y₂ σ < 1 →
      ∑ σ ∈ C₁, y₁ σ • (v σ - p) = ∑ σ ∈ C₂, y₂ σ • (v σ - p) →
      C₁ = C₂ ∧ ∀ σ ∈ C₁, y₁ σ = y₂ σ := by
    intro C₁ hC₁ C₂ hC₂ y₁ y₂ hy₁p _ hy₂p _ hsum
    obtain ⟨_, _, hval₁⟩ := hchains_spec C₁ hC₁
    obtain ⟨_, _, hval₂⟩ := hchains_spec C₂ hC₂
    -- Apply L0.linear to ∑ y₁ σ • (v σ - p) = ∑ y₂ σ • (v σ - p)
    have hL0eq : ∑ σ ∈ C₁, (y₁ σ * (rayScale (q σ))⁻¹) • q σ =
        ∑ σ ∈ C₂, (y₂ σ * (rayScale (q σ))⁻¹) • q σ := by
      have h1 : L0.linear (∑ σ ∈ C₁, y₁ σ • (v σ - p)) = L0.linear (∑ σ ∈ C₂, y₂ σ • (v σ - p)) :=
        congr_arg L0.linear hsum
      rw [map_sum, map_sum] at h1
      have hL : ∀ (C : Finset (Fin M → Ordering)), (∀ σ ∈ C, σ ∈ valid) →
          ∀ (y : (Fin M → Ordering) → ℝ),
          ∑ σ ∈ C, L0.linear (y σ • (v σ - p)) = ∑ σ ∈ C, (y σ * (rayScale (q σ))⁻¹) • q σ := by
        intro C hCv y
        refine Finset.sum_congr rfl fun σ hσ => ?_
        have hvs := hv_spec σ (hCv σ hσ)
        have hq_eq : (rayScale (q σ))⁻¹ • q σ = L0 (v σ) := by
          calc (rayScale (q σ))⁻¹ • q σ
              = (rayScale (q σ))⁻¹ • (rayScale (q σ) • L0 (v σ)) := by rw [hvs.2.2]
            _ = L0 (v σ) := by rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hvs.1), one_smul]
        rw [map_smul, hL0_lin, mul_smul, hq_eq]
      rwa [hL C₁ hval₁ y₁, hL C₂ hval₂ y₂] at h1
    have ⟨hCeq, hx_eq⟩ := hrn_unique C₁ hC₁ C₂ hC₂
      (fun σ => y₁ σ * (rayScale (q σ))⁻¹) (fun σ => y₂ σ * (rayScale (q σ))⁻¹)
      (fun σ hσ => mul_pos (hy₁p σ hσ) (inv_pos.mpr (hv_spec σ (hval₁ σ hσ)).1))
      (fun σ hσ => mul_pos (hy₂p σ hσ) (inv_pos.mpr (hv_spec σ (hval₂ σ hσ)).1))
      hL0eq
    refine ⟨hCeq, fun σ hσ => ?_⟩
    exact mul_right_cancel₀ (inv_ne_zero (ne_of_gt (hv_spec σ (hval₁ σ hσ)).1)) (hx_eq σ hσ)
  exact ⟨{
    M := M
    M0 := M0
    D := D
    D_eq := scd.D_eq
    star_sub_sublevel := hstar_sublevel
    p := p
    x0 := x0
    x0_mem := hx0_mem
    Φ_x0 := hx0_eq
    p_vanish := hp_vanish
    valid := valid
    chains := chains
    q := q
    v := v
    v_vanish := fun σ hσ t ht => hLset_vanish (v σ) (hv_spec σ hσ).2.1 t ht
    chains_spec := hchains_spec
    chains_down := hchains_down
    q_linIndep := hq_linIndep
    v_linIndep := hv_linIndep
    q_norm_sum := hq_norm_sum
    rn_cover := hrn_cover
    rn_unique := hrn_unique
    star_mem_of_combo := hstar_mem_of_combo
    star_notMem_of_sum_one := hstar_notMem_of_sum_one
    star_cover := hstar_cover
    star_unique := hstar_unique
  }⟩

/-! #### Staircase shell transfer and PL-isomorphism of open stars -/

noncomputable def shellRadius (m : ℕ) : ℝ := 1 - (2 : ℝ)⁻¹ ^ m

lemma shellRadius_zero : shellRadius 0 = 0 := by
  simp [shellRadius]

lemma shellRadius_one : shellRadius 1 = 1 / 2 := by
  simp [shellRadius]; norm_num

lemma shellRadius_pos {m : ℕ} (hm : 1 ≤ m) : 0 < shellRadius m := by
  dsimp only [shellRadius]
  have h1 : (2 : ℝ)⁻¹ ^ m ≤ (2 : ℝ)⁻¹ ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
  norm_num at h1
  linarith

lemma shellRadius_lt_one (m : ℕ) : shellRadius m < 1 := by
  dsimp only [shellRadius]
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m := pow_pos (by norm_num) m
  linarith

lemma shellRadius_lt_succ (m : ℕ) : shellRadius m < shellRadius (m + 1) := by
  dsimp only [shellRadius]
  rw [pow_succ]
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m := pow_pos (by norm_num) m
  linarith

lemma shellRadius_strictMono : StrictMono shellRadius :=
  strictMono_nat_of_lt_succ shellRadius_lt_succ

lemma exists_shellRadius_gt {s : ℝ} (hs : s < 1) : ∃ m : ℕ, s < shellRadius m := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hs) (by norm_num : (2 : ℝ)⁻¹ < 1)
  exact ⟨m, by dsimp only [shellRadius]; linarith⟩

/-- Piecewise linear prefix-sum transfer function on a shell `[c₁, c₂] → [d₁, d₂]`. -/
noncomputable def staircasePhi (c₁ c₂ d₁ d₂ S a : ℝ) : ℝ :=
  let θ := c₁ * (c₂ - S) / (c₂ - c₁)
  (d₁ / c₁) * min a θ + (d₂ / c₂) * max 0 (a - θ)

lemma staircasePhi_mono {c₁ c₂ d₁ d₂ S a b : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hab : a ≤ b) :
    staircasePhi c₁ c₂ d₁ d₂ S a ≤ staircasePhi c₁ c₂ d₁ d₂ S b := by
  dsimp only [staircasePhi]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (min_le_min_right _ hab) (div_nonneg hd₁.le hc₁.le)
  · exact mul_le_mul_of_nonneg_left (max_le_max_left 0 (sub_le_sub_right hab _))
      (div_nonneg hd₂.le hc₂.le)

lemma staircasePhi_strictMono {c₁ c₂ d₁ d₂ S a b : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hab : a < b) :
    staircasePhi c₁ c₂ d₁ d₂ S a < staircasePhi c₁ c₂ d₁ d₂ S b := by
  dsimp only [staircasePhi]
  set θ := c₁ * (c₂ - S) / (c₂ - c₁)
  have h1 : 0 < d₁ / c₁ := div_pos hd₁ hc₁
  have h2 : 0 < d₂ / c₂ := div_pos hd₂ hc₂
  by_cases ha : a < θ
  · have hmin : min a θ < min b θ := by rw [min_eq_left ha.le]; exact lt_min hab ha
    have hmax : max 0 (a - θ) ≤ max 0 (b - θ) := max_le_max_left 0 (by linarith)
    nlinarith
  · push Not at ha
    have hmin : min a θ ≤ min b θ := min_le_min_right θ hab.le
    have hmax : max 0 (a - θ) < max 0 (b - θ) := by
      rw [max_eq_right (sub_nonneg.mpr ha), max_eq_right (sub_nonneg.mpr (ha.trans hab.le))]
      linarith
    nlinarith

lemma staircasePhi_zero {c₁ c₂ d₁ d₂ S : ℝ}
    (hc₁ : 0 < c₁) (hc : c₁ < c₂) (hS : S ≤ c₂) :
    staircasePhi c₁ c₂ d₁ d₂ S 0 = 0 := by
  dsimp only [staircasePhi]
  have hθ : 0 ≤ c₁ * (c₂ - S) / (c₂ - c₁) :=
    div_nonneg (mul_nonneg hc₁.le (sub_nonneg.mpr hS)) (sub_pos.mpr hc).le
  rw [min_eq_left hθ, mul_zero, zero_add, max_eq_left (by linarith), mul_zero]

lemma staircasePhi_at_S {c₁ c₂ d₁ d₂ S : ℝ}
    (hc₁ : 0 < c₁) (hc : c₁ < c₂) (hS₁ : c₁ ≤ S) (_hS₂ : S ≤ c₂) :
    staircasePhi c₁ c₂ d₁ d₂ S S = (d₁ * (c₂ - S) + d₂ * (S - c₁)) / (c₂ - c₁) := by
  dsimp only [staircasePhi]
  have hc₂ : 0 < c₂ := lt_trans hc₁ hc
  have hdiff : c₂ - c₁ ≠ 0 := ne_of_gt (sub_pos.mpr hc)
  have hSθ : S - c₁ * (c₂ - S) / (c₂ - c₁) = c₂ * (S - c₁) / (c₂ - c₁) := by
    field_simp [hdiff]; ring
  have hθle : c₁ * (c₂ - S) / (c₂ - c₁) ≤ S := by
    have hnn : 0 ≤ c₂ * (S - c₁) / (c₂ - c₁) :=
      div_nonneg (mul_nonneg hc₂.le (sub_nonneg.mpr hS₁)) (sub_pos.mpr hc).le
    linarith
  rw [min_eq_right hθle, max_eq_right (sub_nonneg.mpr hθle), hSθ]
  have hc₁ne : c₁ ≠ 0 := ne_of_gt hc₁
  have hc₂ne : c₂ ≠ 0 := ne_of_gt hc₂
  field_simp [hc₁ne, hc₂ne, hdiff]

lemma staircasePhi_left_inv {c₁ c₂ d₁ d₂ S a : ℝ}
    (hc₁ : 0 < c₁) (hc : c₁ < c₂) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (_hS₁ : c₁ ≤ S) (_hS₂ : S ≤ c₂) (_ha : 0 ≤ a) :
    staircasePhi d₁ d₂ c₁ c₂ ((d₁ * (c₂ - S) + d₂ * (S - c₁)) / (c₂ - c₁))
      (staircasePhi c₁ c₂ d₁ d₂ S a) = a := by
  have hc₂ : 0 < c₂ := lt_trans hc₁ hc
  have hd₂ : 0 < d₂ := lt_trans hd₁ hd
  have hc₁ne : c₁ ≠ 0 := ne_of_gt hc₁
  have hc₂ne : c₂ ≠ 0 := ne_of_gt hc₂
  have hd₁ne : d₁ ≠ 0 := ne_of_gt hd₁
  have hd₂ne : d₂ ≠ 0 := ne_of_gt hd₂
  have hcdiff : c₂ - c₁ ≠ 0 := ne_of_gt (sub_pos.mpr hc)
  have hddiff : d₂ - d₁ ≠ 0 := ne_of_gt (sub_pos.mpr hd)
  set θ := c₁ * (c₂ - S) / (c₂ - c₁)
  set S' := (d₁ * (c₂ - S) + d₂ * (S - c₁)) / (c₂ - c₁)
  set θ' := d₁ * (d₂ - S') / (d₂ - d₁)
  have hθ'_eq : θ' = (d₁ / c₁) * θ := by
    dsimp only [θ', S', θ]
    field_simp [hc₁ne, hcdiff, hddiff]; ring
  dsimp only [staircasePhi]
  by_cases haθ : a ≤ θ
  · have hφ : (d₁ / c₁) * min a θ + (d₂ / c₂) * max 0 (a - θ) = (d₁ / c₁) * a := by
      rw [min_eq_left haθ, max_eq_left (sub_nonpos.mpr haθ), mul_zero, add_zero]
    rw [hφ]
    have hle : (d₁ / c₁) * a ≤ θ' := by
      rw [hθ'_eq]; exact mul_le_mul_of_nonneg_left haθ (div_nonneg hd₁.le hc₁.le)
    rw [min_eq_left hle, max_eq_left (sub_nonpos.mpr hle), mul_zero, add_zero]
    field_simp [hc₁ne, hd₁ne]
  · push Not at haθ
    have hφ : (d₁ / c₁) * min a θ + (d₂ / c₂) * max 0 (a - θ) = θ' + (d₂ / c₂) * (a - θ) := by
      rw [min_eq_right haθ.le, max_eq_right (sub_nonneg.mpr haθ.le), ← hθ'_eq]
    rw [hφ]
    have hge : θ' ≤ θ' + (d₂ / c₂) * (a - θ) := by
      have : 0 ≤ (d₂ / c₂) * (a - θ) := mul_nonneg (div_nonneg hd₂.le hc₂.le) (sub_nonneg.mpr haθ.le)
      linarith
    rw [min_eq_right hge, max_eq_right (sub_nonneg.mpr hge), add_sub_cancel_left]
    rw [hθ'_eq]
    field_simp [hc₁ne, hc₂ne, hd₁ne, hd₂ne]; ring

noncomputable def staircasePrefixLo {M : ℕ} (C : Finset (Fin M → Ordering))
    (x : (Fin M → Ordering) → ℝ) (σ : Fin M → Ordering) : ℝ :=
  ∑ τ ∈ C.filter (fun τ => signCard τ < signCard σ), x τ

noncomputable def staircaseTransfer {M : ℕ} (C : Finset (Fin M → Ordering))
    (c₁ c₂ d₁ d₂ : ℝ) (x : (Fin M → Ordering) → ℝ) (σ : Fin M → Ordering) : ℝ :=
  let S := ∑ τ ∈ C, x τ
  let plo := staircasePrefixLo C x σ
  staircasePhi c₁ c₂ d₁ d₂ S (plo + x σ) - staircasePhi c₁ c₂ d₁ d₂ S plo

lemma signChain_prefix_telescope {M : ℕ} (f : ℝ → ℝ) (x : (Fin M → Ordering) → ℝ) :
    ∀ (k : ℕ) (C : Finset (Fin M → Ordering)), C.card = k → IsSignChain C →
      ∑ σ ∈ C, (f (staircasePrefixLo C x σ + x σ) - f (staircasePrefixLo C x σ)) =
        f (∑ τ ∈ C, x τ) - f 0 := by
  classical
  intro k
  induction k with
  | zero =>
    intro C hcard _
    rw [Finset.card_eq_zero.mp hcard]
    simp
  | succ k ih =>
    intro C hcard hch
    have hne : C.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨σm, hσmC, hmax⟩ := hch.exists_max hne
    let C' := C.erase σm
    have hC'card : C'.card = k := by rw [Finset.card_erase_of_mem hσmC, hcard]; omega
    have hC'ch : IsSignChain C' := fun a ha b hb =>
      hch a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
    have hfilt_m : C.filter (fun τ => signCard τ < signCard σm) = C' := by
      ext τ
      simp only [Finset.mem_filter, C', Finset.mem_erase]
      constructor
      · rintro ⟨hτC, hlt⟩
        exact ⟨fun heq => lt_irrefl _ (heq ▸ hlt), hτC⟩
      · rintro ⟨hne', hτC⟩
        exact ⟨hτC, signCard_lt_of_signLt ⟨hmax τ hτC, hne'⟩⟩
    have hplo_m : staircasePrefixLo C x σm = ∑ τ ∈ C', x τ := by
      dsimp only [staircasePrefixLo]; rw [hfilt_m]
    have hphi_m : staircasePrefixLo C x σm + x σm = ∑ τ ∈ C, x τ := by
      rw [hplo_m, add_comm, Finset.add_sum_erase C x hσmC]
    have hplo_rest : ∀ τ ∈ C', staircasePrefixLo C x τ = staircasePrefixLo C' x τ := by
      intro τ hτ
      dsimp only [staircasePrefixLo]
      congr 1
      ext u
      simp only [Finset.mem_filter, C', Finset.mem_erase]
      constructor
      · rintro ⟨huC, hult⟩
        refine ⟨⟨fun heq => ?_, huC⟩, hult⟩
        have hlt_τ : signCard τ < signCard σm :=
          signCard_lt_of_signLt ⟨hmax τ (Finset.mem_of_mem_erase hτ), Finset.ne_of_mem_erase hτ⟩
        rw [heq] at hult
        omega
      · rintro ⟨⟨_, huC⟩, hult⟩
        exact ⟨huC, hult⟩
    rw [← Finset.add_sum_erase C _ hσmC, hphi_m, hplo_m]
    have hrest : ∑ σ ∈ C', (f (staircasePrefixLo C x σ + x σ) - f (staircasePrefixLo C x σ)) =
        f (∑ τ ∈ C', x τ) - f 0 := by
      rw [Finset.sum_congr rfl fun σ hσ => by rw [hplo_rest σ hσ]]
      exact ih C' hC'card hC'ch
    change (f (∑ τ ∈ C, x τ) - f (∑ τ ∈ C', x τ)) +
        ∑ σ ∈ C', (f (staircasePrefixLo C x σ + x σ) - f (staircasePrefixLo C x σ)) =
      f (∑ τ ∈ C, x τ) - f 0
    rw [hrest]; ring

lemma staircasePrefixLo_transfer {M : ℕ} {C : Finset (Fin M → Ordering)} (hch : IsSignChain C)
    {c₁ c₂ d₁ d₂ : ℝ} (hc₁ : 0 < c₁) (hc : c₁ < c₂) {x : (Fin M → Ordering) → ℝ}
    (hS : ∑ τ ∈ C, x τ ≤ c₂) (σ : Fin M → Ordering) :
    staircasePrefixLo C (staircaseTransfer C c₁ c₂ d₁ d₂ x) σ =
      staircasePhi c₁ c₂ d₁ d₂ (∑ τ ∈ C, x τ) (staircasePrefixLo C x σ) := by
  classical
  let C' := C.filter (fun τ => signCard τ < signCard σ)
  have hC'ch : IsSignChain C' := fun a ha b hb =>
    hch a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
  have hplo_eq : ∀ τ ∈ C', staircasePrefixLo C x τ = staircasePrefixLo C' x τ := by
    intro τ hτ
    have hτlt : signCard τ < signCard σ := (Finset.mem_filter.mp hτ).2
    dsimp only [staircasePrefixLo]
    congr 1
    ext u
    simp only [Finset.mem_filter, C']
    exact ⟨fun ⟨huC, hult⟩ => ⟨⟨huC, lt_trans hult hτlt⟩, hult⟩,
      fun ⟨⟨huC, _⟩, hult⟩ => ⟨huC, hult⟩⟩
  change ∑ τ ∈ C',
      (staircasePhi c₁ c₂ d₁ d₂ (∑ u ∈ C, x u) (staircasePrefixLo C x τ + x τ) -
       staircasePhi c₁ c₂ d₁ d₂ (∑ u ∈ C, x u) (staircasePrefixLo C x τ)) =
    staircasePhi c₁ c₂ d₁ d₂ (∑ u ∈ C, x u) (∑ τ ∈ C', x τ)
  have hcongr : ∑ τ ∈ C',
      (staircasePhi c₁ c₂ d₁ d₂ (∑ u ∈ C, x u) (staircasePrefixLo C x τ + x τ) -
       staircasePhi c₁ c₂ d₁ d₂ (∑ u ∈ C, x u) (staircasePrefixLo C x τ)) =
      ∑ τ ∈ C',
      (staircasePhi c₁ c₂ d₁ d₂ (∑ u ∈ C, x u) (staircasePrefixLo C' x τ + x τ) -
       staircasePhi c₁ c₂ d₁ d₂ (∑ u ∈ C, x u) (staircasePrefixLo C' x τ)) :=
    Finset.sum_congr rfl fun τ hτ => by rw [hplo_eq τ hτ]
  rw [hcongr, signChain_prefix_telescope _ x C'.card C' rfl hC'ch,
    staircasePhi_zero hc₁ hc hS, sub_zero]

lemma staircaseTransfer_nonneg {M : ℕ} {C : Finset (Fin M → Ordering)} {c₁ c₂ d₁ d₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    {x : (Fin M → Ordering) → ℝ} {σ : Fin M → Ordering} (hx : 0 ≤ x σ) :
    0 ≤ staircaseTransfer C c₁ c₂ d₁ d₂ x σ :=
  sub_nonneg.mpr (staircasePhi_mono hc₁ hc₂ hd₁ hd₂ (by linarith))

lemma staircaseTransfer_pos {M : ℕ} {C : Finset (Fin M → Ordering)} {c₁ c₂ d₁ d₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    {x : (Fin M → Ordering) → ℝ} {σ : Fin M → Ordering} (hx : 0 < x σ) :
    0 < staircaseTransfer C c₁ c₂ d₁ d₂ x σ :=
  sub_pos.mpr (staircasePhi_strictMono hc₁ hc₂ hd₁ hd₂ (by linarith))

lemma staircaseTransfer_eq_zero {M : ℕ} {C : Finset (Fin M → Ordering)} {c₁ c₂ d₁ d₂ : ℝ}
    {x : (Fin M → Ordering) → ℝ} {σ : Fin M → Ordering} (hx : x σ = 0) :
    staircaseTransfer C c₁ c₂ d₁ d₂ x σ = 0 := by
  dsimp only [staircaseTransfer]; rw [hx, add_zero, sub_self]

lemma staircaseTransfer_subchain {M : ℕ} {C C' : Finset (Fin M → Ordering)} (hsub : C' ⊆ C)
    {c₁ c₂ d₁ d₂ : ℝ} {x : (Fin M → Ordering) → ℝ}
    (hzero : ∀ σ ∈ C, σ ∉ C' → x σ = 0) (σ : Fin M → Ordering) :
    staircaseTransfer C c₁ c₂ d₁ d₂ x σ = staircaseTransfer C' c₁ c₂ d₁ d₂ x σ := by
  classical
  have hS : ∑ τ ∈ C', x τ = ∑ τ ∈ C, x τ := Finset.sum_subset hsub hzero
  have hplo : staircasePrefixLo C' x σ = staircasePrefixLo C x σ := by
    dsimp only [staircasePrefixLo]
    refine Finset.sum_subset (Finset.filter_subset_filter _ hsub) fun τ hτ hτ' => ?_
    have hτf := Finset.mem_filter.mp hτ
    exact hzero τ hτf.1 fun h => hτ' (Finset.mem_filter.mpr ⟨h, hτf.2⟩)
  dsimp only [staircaseTransfer]
  rw [hS, hplo]

lemma staircaseTransfer_sum {M : ℕ} {C : Finset (Fin M → Ordering)} (hch : IsSignChain C)
    {c₁ c₂ d₁ d₂ : ℝ} (hc₁ : 0 < c₁) (hc : c₁ < c₂) {x : (Fin M → Ordering) → ℝ}
    (hS₁ : c₁ ≤ ∑ τ ∈ C, x τ) (hS₂ : ∑ τ ∈ C, x τ ≤ c₂) :
    ∑ σ ∈ C, staircaseTransfer C c₁ c₂ d₁ d₂ x σ =
      (d₁ * (c₂ - ∑ τ ∈ C, x τ) + d₂ * (∑ τ ∈ C, x τ - c₁)) / (c₂ - c₁) := by
  dsimp only [staircaseTransfer]
  rw [signChain_prefix_telescope _ x C.card C rfl hch,
    staircasePhi_zero hc₁ hc hS₂, sub_zero, staircasePhi_at_S hc₁ hc hS₁ hS₂]

lemma staircaseTransfer_sum_mem_Icc {M : ℕ} {C : Finset (Fin M → Ordering)} (hch : IsSignChain C)
    {c₁ c₂ d₁ d₂ : ℝ} (hc₁ : 0 < c₁) (hc : c₁ < c₂) (hd : d₁ ≤ d₂)
    {x : (Fin M → Ordering) → ℝ} (hS₁ : c₁ ≤ ∑ τ ∈ C, x τ) (hS₂ : ∑ τ ∈ C, x τ ≤ c₂) :
    d₁ ≤ ∑ σ ∈ C, staircaseTransfer C c₁ c₂ d₁ d₂ x σ ∧
    ∑ σ ∈ C, staircaseTransfer C c₁ c₂ d₁ d₂ x σ ≤ d₂ := by
  rw [staircaseTransfer_sum hch hc₁ hc hS₁ hS₂]
  have hpos : 0 < c₂ - c₁ := sub_pos.mpr hc
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos]; nlinarith

lemma staircaseTransfer_at_left {M : ℕ} {C : Finset (Fin M → Ordering)}
    {c₁ c₂ d₁ d₂ : ℝ} (_hc₁ : 0 < c₁) (hc : c₁ < c₂) {x : (Fin M → Ordering) → ℝ}
    (hxnn : ∀ τ ∈ C, 0 ≤ x τ) (hS : ∑ τ ∈ C, x τ = c₁) {σ : Fin M → Ordering} (hσ : σ ∈ C) :
    staircaseTransfer C c₁ c₂ d₁ d₂ x σ = (d₁ / c₁) * x σ := by
  classical
  dsimp only [staircaseTransfer, staircasePhi]
  rw [hS]
  have hdiff : c₂ - c₁ ≠ 0 := ne_of_gt (sub_pos.mpr hc)
  have hθ : c₁ * (c₂ - c₁) / (c₂ - c₁) = c₁ := mul_div_cancel_right₀ c₁ hdiff
  rw [hθ]
  have hsub_le : staircasePrefixLo C x σ + x σ ≤ c₁ := by
    rw [← hS]
    let C' := insert σ (C.filter (fun τ => signCard τ < signCard σ))
    have hnot : σ ∉ C.filter (fun τ => signCard τ < signCard σ) := fun h =>
      lt_irrefl _ (Finset.mem_filter.mp h).2
    have hsum_eq : ∑ τ ∈ C', x τ = staircasePrefixLo C x σ + x σ := by
      dsimp only [C', staircasePrefixLo]; rw [Finset.sum_insert hnot, add_comm]
    rw [← hsum_eq]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun τ hτ _ => hxnn τ hτ)
    exact Finset.insert_subset hσ (Finset.filter_subset _ C)
  have hplo_le : staircasePrefixLo C x σ ≤ c₁ := by linarith [hxnn σ hσ]
  rw [min_eq_left hsub_le, min_eq_left hplo_le,
    max_eq_left (sub_nonpos.mpr hsub_le), max_eq_left (sub_nonpos.mpr hplo_le)]
  ring

lemma staircaseTransfer_at_right {M : ℕ} {C : Finset (Fin M → Ordering)}
    {c₁ c₂ d₁ d₂ : ℝ} {x : (Fin M → Ordering) → ℝ}
    (hxnn : ∀ τ ∈ C, 0 ≤ x τ) (hS : ∑ τ ∈ C, x τ = c₂) {σ : Fin M → Ordering} (hσ : σ ∈ C) :
    staircaseTransfer C c₁ c₂ d₁ d₂ x σ = (d₂ / c₂) * x σ := by
  classical
  dsimp only [staircaseTransfer, staircasePhi]
  rw [hS, sub_self, mul_zero, zero_div]
  have hplo_nn : 0 ≤ staircasePrefixLo C x σ :=
    Finset.sum_nonneg fun τ hτ => hxnn τ (Finset.mem_filter.mp hτ).1
  have hphi_nn : 0 ≤ staircasePrefixLo C x σ + x σ := add_nonneg hplo_nn (hxnn σ hσ)
  rw [min_eq_right hphi_nn, min_eq_right hplo_nn, sub_zero, sub_zero,
    max_eq_right hphi_nn, max_eq_right hplo_nn]
  ring

lemma staircaseTransfer_inv {M : ℕ} {C : Finset (Fin M → Ordering)} (hch : IsSignChain C)
    {c₁ c₂ d₁ d₂ : ℝ} (hc₁ : 0 < c₁) (hc : c₁ < c₂) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    {x : (Fin M → Ordering) → ℝ} (hxnn : ∀ τ ∈ C, 0 ≤ x τ)
    (hS₁ : c₁ ≤ ∑ τ ∈ C, x τ) (hS₂ : ∑ τ ∈ C, x τ ≤ c₂)
    {σ : Fin M → Ordering} (hσ : σ ∈ C) :
    staircaseTransfer C d₁ d₂ c₁ c₂ (staircaseTransfer C c₁ c₂ d₁ d₂ x) σ = x σ := by
  let y := staircaseTransfer C c₁ c₂ d₁ d₂ x
  have hSy : ∑ τ ∈ C, y τ = (d₁ * (c₂ - ∑ τ ∈ C, x τ) + d₂ * (∑ τ ∈ C, x τ - c₁)) / (c₂ - c₁) :=
    staircaseTransfer_sum hch hc₁ hc hS₁ hS₂
  have hplo_y : staircasePrefixLo C y σ =
      staircasePhi c₁ c₂ d₁ d₂ (∑ τ ∈ C, x τ) (staircasePrefixLo C x σ) :=
    staircasePrefixLo_transfer hch hc₁ hc hS₂ σ
  have hphi_y : staircasePrefixLo C y σ + y σ =
      staircasePhi c₁ c₂ d₁ d₂ (∑ τ ∈ C, x τ) (staircasePrefixLo C x σ + x σ) := by
    rw [hplo_y]; dsimp only [y, staircaseTransfer]; ring
  have hplo_nn : 0 ≤ staircasePrefixLo C x σ :=
    Finset.sum_nonneg fun τ hτ => hxnn τ (Finset.mem_filter.mp hτ).1
  have hphi_nn : 0 ≤ staircasePrefixLo C x σ + x σ := add_nonneg hplo_nn (hxnn σ hσ)
  change staircasePhi d₁ d₂ c₁ c₂ (∑ τ ∈ C, y τ) (staircasePrefixLo C y σ + y σ) -
      staircasePhi d₁ d₂ c₁ c₂ (∑ τ ∈ C, y τ) (staircasePrefixLo C y σ) = x σ
  rw [hSy, hphi_y, hplo_y,
    staircasePhi_left_inv hc₁ hc hd₁ hd hS₁ hS₂ hphi_nn,
    staircasePhi_left_inv hc₁ hc hd₁ hd hS₁ hS₂ hplo_nn]
  ring

lemma isPLOn_staircaseTransfer {M k : ℕ} (C : Finset (Fin M → Ordering))
    (c₁ c₂ d₁ d₂ : ℝ) (x : (Fin M → Ordering) → (Fin k → ℝ) → ℝ)
    (hx : ∀ τ, IsPLOn (x τ) Set.univ) (σ : Fin M → Ordering) :
    IsPLOn (fun u => staircaseTransfer C c₁ c₂ d₁ d₂ (fun τ => x τ u) σ) Set.univ := by
  classical
  have hS : IsPLOn (fun u => ∑ τ ∈ C, x τ u) Set.univ :=
    isPLOn_finset_sum C isOpen_univ (fun τ _ => hx τ)
  have hθ : IsPLOn (fun u => c₁ * (c₂ - ∑ τ ∈ C, x τ u) / (c₂ - c₁)) Set.univ := by
    have h1 : IsPLOn (fun u => (c₁ / (c₂ - c₁)) • (c₂ - ∑ τ ∈ C, x τ u)) Set.univ :=
      isPLOn_smul_const _ (isPLOn_sub (isPLOn_const c₂ isOpen_univ) hS)
    refine isPLOn_congr h1 fun u _ => ?_
    change c₁ * (c₂ - ∑ τ ∈ C, x τ u) / (c₂ - c₁) = (c₁ / (c₂ - c₁)) * (c₂ - ∑ τ ∈ C, x τ u)
    ring
  have hplo : IsPLOn (fun u => staircasePrefixLo C (fun τ => x τ u) σ) Set.univ :=
    isPLOn_finset_sum _ isOpen_univ (fun τ _ => hx τ)
  have hphi : IsPLOn (fun u => staircasePrefixLo C (fun τ => x τ u) σ + x σ u) Set.univ :=
    isPLOn_add hplo (hx σ)
  have hPhi : ∀ (a : (Fin k → ℝ) → ℝ), IsPLOn a Set.univ →
      IsPLOn (fun u => staircasePhi c₁ c₂ d₁ d₂ (∑ τ ∈ C, x τ u) (a u)) Set.univ := by
    intro a ha
    have h1 : IsPLOn (fun u => (d₁ / c₁) • min (a u) (c₁ * (c₂ - ∑ τ ∈ C, x τ u) / (c₂ - c₁))) Set.univ :=
      isPLOn_smul_const _ (isPLOn_min ha hθ)
    have h2 : IsPLOn (fun u => (d₂ / c₂) • max 0 (a u - c₁ * (c₂ - ∑ τ ∈ C, x τ u) / (c₂ - c₁))) Set.univ :=
      isPLOn_smul_const _ (isPLOn_max (isPLOn_const 0 isOpen_univ) (isPLOn_sub ha hθ))
    exact isPLOn_add h1 h2
  exact isPLOn_sub (hPhi _ hphi) (hPhi _ hplo)

noncomputable def shellBwdCoord {M : ℕ} (C : Finset (Fin M → Ordering)) (m : ℕ)
    (x : (Fin M → Ordering) → ℝ) (σ : Fin M → Ordering) : ℝ :=
  if m = 0 then (1 / 2 : ℝ) * x σ
  else staircaseTransfer C (m : ℝ) ((m : ℝ) + 1) (shellRadius m) (shellRadius (m + 1)) x σ

noncomputable def shellFwdCoord {M : ℕ} (C : Finset (Fin M → Ordering)) (m : ℕ)
    (y : (Fin M → Ordering) → ℝ) (σ : Fin M → Ordering) : ℝ :=
  if m = 0 then (2 : ℝ) * y σ
  else staircaseTransfer C (shellRadius m) (shellRadius (m + 1)) (m : ℝ) ((m : ℝ) + 1) y σ

lemma isClosedPolyhedron_cone_shell {d : ℕ} {ι : Type*} [Fintype ι]
    (w : ι → (Fin d → ℝ)) (g : (Fin d → ℝ) →ₗ[ℝ] (ι → ℝ)) (p0 : Fin d → ℝ) (a b : ℝ) :
    IsClosedPolyhedron {z : Fin d → ℝ |
      (∑ i : ι, g (z - p0) i • w i = z - p0) ∧
      (∀ i : ι, 0 ≤ g (z - p0) i) ∧
      a ≤ ∑ i : ι, g (z - p0) i ∧
      ∑ i : ι, g (z - p0) i ≤ b} := by
  let shift : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ) :=
    AffineMap.id ℝ (Fin d → ℝ) - AffineMap.const ℝ (Fin d → ℝ) p0
  let S0 : Set (Fin d → ℝ) :=
    {u : Fin d → ℝ | (∑ i : ι, g u i • w i = u) ∧ (∀ i : ι, 0 ≤ g u i) ∧
      a ≤ ∑ i : ι, g u i ∧ ∑ i : ι, g u i ≤ b}
  have hpre : shift ⁻¹' S0 = {z : Fin d → ℝ |
      (∑ i : ι, g (z - p0) i • w i = z - p0) ∧
      (∀ i : ι, 0 ≤ g (z - p0) i) ∧
      a ≤ ∑ i : ι, g (z - p0) i ∧
      ∑ i : ι, g (z - p0) i ≤ b} := rfl
  rw [← hpre]
  refine isClosedPolyhedron_preimage_affine shift ?_
  let lEq : Fin d → (Fin d → ℝ) →ₗ[ℝ] ℝ := fun j =>
    { toFun := fun u => (∑ i : ι, g u i • w i) j - u j
      map_add' := fun u₁ u₂ => by
        simp only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib, Finset.sum_apply,
          Pi.smul_apply]; ring
      map_smul' := fun r u => by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, RingHom.id_apply]
        rw [mul_sub, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun _ _ => by ring }
  let lSum : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u => ∑ i : ι, g u i
      map_add' := fun u₁ u₂ => by simp only [map_add, Pi.add_apply, Finset.sum_add_distrib]
      map_smul' := fun r u => by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply] }
  let P1 : Set (Fin d → ℝ) := ⋂ j ∈ (Finset.univ : Finset (Fin d)),
    ({u | lEq j u ≤ 0} ∩ {u | (-lEq j) u ≤ 0})
  let P2 : Set (Fin d → ℝ) := ⋂ i ∈ (Finset.univ : Finset ι),
    {u | (-(LinearMap.proj (R := ℝ) i).comp g) u ≤ 0}
  let P3 : Set (Fin d → ℝ) := {u | (-lSum) u ≤ -a} ∩ {u | lSum u ≤ b}
  have hS0 : S0 = (P1 ∩ P2) ∩ P3 := by
    ext u
    simp only [S0, P1, P2, P3, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Finset.mem_univ, forall_true_left, LinearMap.neg_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, lEq, lSum, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨heq, hnn, ha, hb⟩
      exact ⟨⟨fun j => ⟨by rw [congr_fun heq j, sub_self], by rw [congr_fun heq j, sub_self, neg_zero]⟩,
        fun i => neg_nonpos.mpr (hnn i)⟩, ⟨neg_le_neg ha, hb⟩⟩
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact ⟨funext fun j => by linarith [(h1 j).1, (h1 j).2],
        fun i => by linarith [h2 i], by linarith, h4⟩
  rw [hS0]
  refine isClosedPolyhedron_inter (isClosedPolyhedron_inter ?_ ?_) ?_
  · exact isClosedPolyhedron_biInter Finset.univ
      (fun j => {u | lEq j u ≤ 0} ∩ {u | (-lEq j) u ≤ 0}) fun j _ =>
        isClosedPolyhedron_inter (isClosedPolyhedron_halfspace (lEq j) 0)
          (isClosedPolyhedron_halfspace (-lEq j) 0)
  · exact isClosedPolyhedron_biInter Finset.univ
      (fun i => {u | (-(LinearMap.proj (R := ℝ) i).comp g) u ≤ 0}) fun i _ =>
        isClosedPolyhedron_halfspace (-((LinearMap.proj (R := ℝ) i).comp g)) 0
  · exact isClosedPolyhedron_inter (isClosedPolyhedron_halfspace (-lSum) (-a))
      (isClosedPolyhedron_halfspace lSum b)

/-- Bijection between `ℝ^n` and `emb.Φ '' openStarSimplex gt τ₀` built by applying `shellBwdCoord` /
`shellFwdCoord` across the matching cone triangulation `mct`. -/
structure ShellBijectionData {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℝ) X] {emb : ProperPLEmbedding n X}
    {gt : GlobalTriangulation emb} {τ₀ : Finset (ℕ →₀ ℝ)}
    (mct : MatchingConeTriangulation gt τ₀) where
  bwdVec : (Fin n → ℝ) → (ℕ →₀ ℝ)
  fwdMap : (ℕ →₀ ℝ) → (Fin n → ℝ)
  bwdVec_mem : ∀ u : Fin n → ℝ, bwdVec u ∈ emb.Φ '' openStarSimplex gt τ₀
  fwd_bwd : ∀ u : Fin n → ℝ, fwdMap (bwdVec u) = u
  bwd_fwd : ∀ z ∈ emb.Φ '' openStarSimplex gt τ₀, bwdVec (fwdMap z) = z
  isPLOn_pi_bwdVec : IsPLOn (fun u => fun i : Fin mct.D => bwdVec u i.val) Set.univ
  fwdMap_eq_on_shell : ∀ C ∈ mct.chains, ∀ m : ℕ, ∀ y : (Fin mct.M → Ordering) → ℝ,
    (∀ σ ∈ C, 0 ≤ y σ) → shellRadius m ≤ ∑ σ ∈ C, y σ → ∑ σ ∈ C, y σ ≤ shellRadius (m + 1) →
    fwdMap (mct.p + ∑ σ ∈ C, y σ • (mct.v σ - mct.p)) =
      ∑ σ ∈ C, shellFwdCoord C m y σ • mct.q σ

lemma exists_shellBijectionData {n : ℕ} (hn : 0 < n) {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℝ) X] {emb : ProperPLEmbedding n X}
    {gt : GlobalTriangulation emb} {τ₀ : Finset (ℕ →₀ ℝ)}
    (mct : MatchingConeTriangulation gt τ₀) :
    Nonempty (ShellBijectionData mct) := by
  classical
  -- Basic properties of shellBwdCoord and shellFwdCoord
  have hbwd_nn : ∀ (C : Finset (Fin mct.M → Ordering)) (m : ℕ)
      (x : (Fin mct.M → Ordering) → ℝ) (σ : Fin mct.M → Ordering),
      0 ≤ x σ → 0 ≤ shellBwdCoord C m x σ := by
    intro C m x σ hx
    dsimp only [shellBwdCoord]
    split_ifs with hm
    · positivity
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      exact staircaseTransfer_nonneg (Nat.cast_pos.mpr hm1) (by positivity)
        (shellRadius_pos hm1) (shellRadius_pos (by omega)) hx
  have hbwd_zero : ∀ (C : Finset (Fin mct.M → Ordering)) (m : ℕ)
      (x : (Fin mct.M → Ordering) → ℝ) (σ : Fin mct.M → Ordering),
      x σ = 0 → shellBwdCoord C m x σ = 0 := by
    intro C m x σ hx
    dsimp only [shellBwdCoord]
    split_ifs
    · rw [hx, mul_zero]
    · exact staircaseTransfer_eq_zero hx
  have hbwd_sub : ∀ {C C' : Finset (Fin mct.M → Ordering)} (hsub : C' ⊆ C) (m : ℕ)
      (x : (Fin mct.M → Ordering) → ℝ),
      (∀ σ ∈ C, σ ∉ C' → x σ = 0) → ∀ σ, shellBwdCoord C m x σ = shellBwdCoord C' m x σ := by
    intro C C' hsub m x hz σ
    dsimp only [shellBwdCoord]
    split_ifs
    · rfl
    · exact staircaseTransfer_subchain hsub hz σ
  have hbwd_sum : ∀ {C : Finset (Fin mct.M → Ordering)} (hch : IsSignChain C) (m : ℕ)
      {x : (Fin mct.M → Ordering) → ℝ},
      (∀ σ ∈ C, 0 ≤ x σ) → (m : ℝ) ≤ ∑ τ ∈ C, x τ → ∑ τ ∈ C, x τ ≤ (m : ℝ) + 1 →
      shellRadius m ≤ ∑ σ ∈ C, shellBwdCoord C m x σ ∧
      ∑ σ ∈ C, shellBwdCoord C m x σ ≤ shellRadius (m + 1) := by
    intro C hch m x hxnn hlo hhi
    dsimp only [shellBwdCoord]
    split_ifs with hm
    · subst hm
      rw [shellRadius_zero, shellRadius_one, ← Finset.mul_sum]
      simp only [Nat.cast_zero, zero_add] at hlo hhi
      constructor <;> linarith
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      exact staircaseTransfer_sum_mem_Icc hch (Nat.cast_pos.mpr hm1) (by linarith)
        (shellRadius_lt_succ m).le hlo hhi
  have hbwd_bdry : ∀ {C : Finset (Fin mct.M → Ordering)} (m : ℕ) {x : (Fin mct.M → Ordering) → ℝ},
      (∀ σ ∈ C, 0 ≤ x σ) →
      ∑ τ ∈ C, x τ = (m : ℝ) + 1 → ∀ σ ∈ C,
      shellBwdCoord C m x σ = shellBwdCoord C (m + 1) x σ := by
    intro C m x hxnn hS σ hσ
    dsimp only [shellBwdCoord]
    have hm1ne : m + 1 ≠ 0 := Nat.succ_ne_zero m
    rw [if_neg hm1ne]
    split_ifs with hm0
    · subst hm0
      have hS1 : ∑ τ ∈ C, x τ = ((1 : ℕ) : ℝ) := by simpa using hS
      rw [staircaseTransfer_at_left (by norm_num) (by norm_num) hxnn hS1 hσ,
        Nat.cast_one, shellRadius_one, div_one]
    · have hS' : ∑ τ ∈ C, x τ = ((m + 1 : ℕ) : ℝ) := by push_cast; exact hS
      rw [staircaseTransfer_at_right hxnn hS hσ,
        staircaseTransfer_at_left (Nat.cast_pos.mpr (Nat.succ_pos m)) (by linarith) hxnn hS' hσ]
      push_cast; rfl
  have hfwd_pos : ∀ (C : Finset (Fin mct.M → Ordering)) (m : ℕ)
      (y : (Fin mct.M → Ordering) → ℝ) (σ : Fin mct.M → Ordering),
      0 < y σ → 0 < shellFwdCoord C m y σ := by
    intro C m y σ hy
    dsimp only [shellFwdCoord]
    split_ifs with hm
    · positivity
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      exact staircaseTransfer_pos (shellRadius_pos hm1) (shellRadius_pos (by omega))
        (Nat.cast_pos.mpr hm1) (by positivity) hy
  have hfwd_zero : ∀ (C : Finset (Fin mct.M → Ordering)) (m : ℕ)
      (y : (Fin mct.M → Ordering) → ℝ) (σ : Fin mct.M → Ordering),
      y σ = 0 → shellFwdCoord C m y σ = 0 := by
    intro C m y σ hy
    dsimp only [shellFwdCoord]
    split_ifs
    · rw [hy, mul_zero]
    · exact staircaseTransfer_eq_zero hy
  have hfwd_sub : ∀ {C C' : Finset (Fin mct.M → Ordering)} (hsub : C' ⊆ C) (m : ℕ)
      (y : (Fin mct.M → Ordering) → ℝ),
      (∀ σ ∈ C, σ ∉ C' → y σ = 0) → ∀ σ, shellFwdCoord C m y σ = shellFwdCoord C' m y σ := by
    intro C C' hsub m y hz σ
    dsimp only [shellFwdCoord]
    split_ifs
    · rfl
    · exact staircaseTransfer_subchain hsub hz σ
  have hfwd_bdry : ∀ {C : Finset (Fin mct.M → Ordering)} (m : ℕ) {y : (Fin mct.M → Ordering) → ℝ},
      (∀ σ ∈ C, 0 ≤ y σ) →
      ∑ τ ∈ C, y τ = shellRadius (m + 1) → ∀ σ ∈ C,
      shellFwdCoord C m y σ = shellFwdCoord C (m + 1) y σ := by
    intro C m y hynn hS σ hσ
    dsimp only [shellFwdCoord]
    have hm1ne : m + 1 ≠ 0 := Nat.succ_ne_zero m
    rw [if_neg hm1ne]
    split_ifs with hm0
    · subst hm0
      rw [staircaseTransfer_at_left (shellRadius_pos le_rfl) (shellRadius_lt_succ 1) hynn hS hσ,
        Nat.cast_one, shellRadius_one]
      ring
    · rw [staircaseTransfer_at_right hynn hS hσ,
        staircaseTransfer_at_left (shellRadius_pos (Nat.succ_pos m)) (shellRadius_lt_succ (m + 1)) hynn hS hσ]
      push_cast; rfl
  have hfwd_bwd_coord : ∀ {C : Finset (Fin mct.M → Ordering)} (hch : IsSignChain C) (m : ℕ)
      {x : (Fin mct.M → Ordering) → ℝ},
      (∀ σ ∈ C, 0 ≤ x σ) → (m : ℝ) ≤ ∑ τ ∈ C, x τ → ∑ τ ∈ C, x τ ≤ (m : ℝ) + 1 →
      ∀ σ ∈ C, shellFwdCoord C m (shellBwdCoord C m x) σ = x σ := by
    intro C hch m x hxnn hlo hhi σ hσ
    by_cases hm : m = 0
    · subst hm
      have h1 : shellBwdCoord C 0 x = fun τ => (1 / 2 : ℝ) * x τ := funext fun τ => if_pos rfl
      rw [h1]; dsimp only [shellFwdCoord]; rw [if_pos rfl]; ring
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      have h1 : shellBwdCoord C m x =
          staircaseTransfer C (m : ℝ) ((m : ℝ) + 1) (shellRadius m) (shellRadius (m + 1)) x :=
        funext fun τ => if_neg hm
      dsimp only [shellFwdCoord]
      rw [if_neg hm, h1]
      exact staircaseTransfer_inv hch (Nat.cast_pos.mpr hm1) (by linarith)
        (shellRadius_pos hm1) (shellRadius_lt_succ m) hxnn hlo hhi hσ
  have hbwd_fwd_coord : ∀ {C : Finset (Fin mct.M → Ordering)} (hch : IsSignChain C) (m : ℕ)
      {y : (Fin mct.M → Ordering) → ℝ},
      (∀ σ ∈ C, 0 ≤ y σ) → shellRadius m ≤ ∑ τ ∈ C, y τ → ∑ τ ∈ C, y τ ≤ shellRadius (m + 1) →
      ∀ σ ∈ C, shellBwdCoord C m (shellFwdCoord C m y) σ = y σ := by
    intro C hch m y hynn hlo hhi σ hσ
    by_cases hm : m = 0
    · subst hm
      have h1 : shellFwdCoord C 0 y = fun τ => (2 : ℝ) * y τ := funext fun τ => if_pos rfl
      rw [h1]; dsimp only [shellBwdCoord]; rw [if_pos rfl]; ring
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      have h1 : shellFwdCoord C m y =
          staircaseTransfer C (shellRadius m) (shellRadius (m + 1)) (m : ℝ) ((m : ℝ) + 1) y :=
        funext fun τ => if_neg hm
      dsimp only [shellBwdCoord]
      rw [if_neg hm, h1]
      exact staircaseTransfer_inv hch (shellRadius_pos hm1) (shellRadius_lt_succ m)
        (Nat.cast_pos.mpr hm1) (by linarith) hynn hlo hhi hσ
  -- Define bwdVec and fwdMap
  let bwdVec : (Fin n → ℝ) → (ℕ →₀ ℝ) := fun u =>
    if hu : u ≠ 0 then
      let C := (mct.rn_cover u hu).choose
      let x := (mct.rn_cover u hu).choose_spec.2.choose
      let m := Nat.floor ‖u‖
      mct.p + ∑ σ ∈ C, shellBwdCoord C m x σ • (mct.v σ - mct.p)
    else mct.p
  have hbwd_eq_shell : ∀ C ∈ mct.chains, ∀ (m : ℕ), ∀ x : (Fin mct.M → Ordering) → ℝ,
      (∀ σ ∈ C, 0 ≤ x σ) → (m : ℝ) ≤ ∑ σ ∈ C, x σ → ∑ σ ∈ C, x σ ≤ (m : ℝ) + 1 →
      bwdVec (∑ σ ∈ C, x σ • mct.q σ) =
        mct.p + ∑ σ ∈ C, shellBwdCoord C m x σ • (mct.v σ - mct.p) := by
    intro C hC m x hxnn hlo hhi
    set u := ∑ σ ∈ C, x σ • mct.q σ
    have hunorm : ‖u‖ = ∑ σ ∈ C, x σ := mct.q_norm_sum C hC x hxnn
    by_cases hu : u = 0
    · rw [hu] at hunorm
      rw [norm_zero] at hunorm
      have hx0 : ∀ σ ∈ C, x σ = 0 := fun σ hσ =>
        (Finset.sum_eq_zero_iff_of_nonneg hxnn).mp hunorm.symm σ hσ
      have hsum0 : ∑ σ ∈ C, shellBwdCoord C m x σ • (mct.v σ - mct.p) = 0 :=
        Finset.sum_eq_zero fun σ hσ => by rw [hbwd_zero C m x σ (hx0 σ hσ), zero_smul]
      rw [hu, hsum0, add_zero]
      dsimp only [bwdVec]
      rw [dif_neg (not_not.mpr rfl)]
    · dsimp only [bwdVec]
      rw [dif_pos hu]
      set C0 := (mct.rn_cover u hu).choose
      have hC0 : C0 ∈ mct.chains := (mct.rn_cover u hu).choose_spec.1
      set x0 := (mct.rn_cover u hu).choose_spec.2.choose
      have hx0p : ∀ σ ∈ C0, 0 < x0 σ := (mct.rn_cover u hu).choose_spec.2.choose_spec.1
      have hx0sum : ∑ σ ∈ C0, x0 σ • mct.q σ = u := (mct.rn_cover u hu).choose_spec.2.choose_spec.2
      let C' := C.filter (fun σ => 0 < x σ)
      have hsub' : C' ⊆ C := Finset.filter_subset _ C
      have hzero' : ∀ σ ∈ C, σ ∉ C' → x σ = 0 := fun σ hσ hσ' =>
        le_antisymm (not_lt.mp fun hp => hσ' (Finset.mem_filter.mpr ⟨hσ, hp⟩)) (hxnn σ hσ)
      have hsum' : ∑ σ ∈ C', x σ • mct.q σ = u := by
        rw [Finset.sum_subset hsub' fun σ hσ hσ' => by rw [hzero' σ hσ hσ', zero_smul]]
      have hne' : C'.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum'
        exact hu hsum'.symm
      have hC' : C' ∈ mct.chains := mct.chains_down C hC C' hsub' hne'
      have ⟨hCeq, hxeq⟩ := mct.rn_unique C0 hC0 C' hC' x0 x hx0p
        (fun σ hσ => (Finset.mem_filter.mp hσ).2) (hx0sum.trans hsum'.symm)
      have hS' : ∑ τ ∈ C', x τ = ‖u‖ := by
        rw [hunorm]; exact Finset.sum_subset hsub' hzero'
      -- Compare m0 := Nat.floor ‖u‖ with m
      let m0 := Nat.floor ‖u‖
      have hm0_le : (m0 : ℝ) ≤ ‖u‖ := Nat.floor_le (norm_nonneg u)
      have hm0_lt : ‖u‖ < (m0 : ℝ) + 1 := Nat.lt_floor_add_one ‖u‖
      have hm_cases : m0 = m ∨ (m0 = m + 1 ∧ ‖u‖ = (m : ℝ) + 1) := by
        have h1 : m ≤ m0 := by
          have : (m : ℝ) < (m0 : ℝ) + 1 := lt_of_le_of_lt (hunorm ▸ hlo) hm0_lt
          have : m < m0 + 1 := by exact_mod_cast this
          omega
        have h2 : m0 ≤ m + 1 := by
          have : (m0 : ℝ) ≤ (m : ℝ) + 1 := le_trans hm0_le (hunorm ▸ hhi)
          exact_mod_cast this
        rcases eq_or_lt_of_le h1 with rfl | hlt
        · exact Or.inl rfl
        · have heq : m0 = m + 1 := by omega
          refine Or.inr ⟨heq, le_antisymm (hunorm ▸ hhi) ?_⟩
          have : ((m + 1 : ℕ) : ℝ) ≤ ‖u‖ := heq ▸ hm0_le
          push_cast at this; exact this
      have hC0_eq : ∑ σ ∈ C0, shellBwdCoord C0 m0 x0 σ • (mct.v σ - mct.p) =
          ∑ σ ∈ C', shellBwdCoord C' m0 x σ • (mct.v σ - mct.p) := by
        rw [hCeq]
        refine Finset.sum_congr rfl fun σ hσ => ?_
        congr 1
        dsimp only [shellBwdCoord, staircaseTransfer, staircasePrefixLo]
        have hS_eq : ∑ τ ∈ C', x0 τ = ∑ τ ∈ C', x τ :=
          Finset.sum_congr rfl fun τ hτ => hxeq τ (hCeq.symm ▸ hτ)
        have hplo_eq : ∑ τ ∈ C'.filter (fun τ => signCard τ < signCard σ), x0 τ =
            ∑ τ ∈ C'.filter (fun τ => signCard τ < signCard σ), x τ :=
          Finset.sum_congr rfl fun τ hτ => hxeq τ (hCeq.symm ▸ (Finset.mem_filter.mp hτ).1)
        rw [hS_eq, hplo_eq, hxeq σ (hCeq.symm ▸ hσ)]
      rw [hC0_eq]
      have hm_eq : ∑ σ ∈ C', shellBwdCoord C' m0 x σ • (mct.v σ - mct.p) =
          ∑ σ ∈ C', shellBwdCoord C' m x σ • (mct.v σ - mct.p) := by
        rcases hm_cases with hmeq | ⟨hmeq, hnorm_eq⟩
        · rw [hmeq]
        · rw [hmeq]
          refine Finset.sum_congr rfl fun σ hσ => ?_
          rw [← hbwd_bdry m (fun τ hτ => (Finset.mem_filter.mp hτ).2.le) (hS'.trans hnorm_eq) σ hσ]
      rw [hm_eq]
      congr 1
      refine (Finset.sum_congr rfl fun σ _ => by rw [← hbwd_sub hsub' m x hzero' σ]).trans ?_
      exact Finset.sum_subset hsub' fun σ hσ hσ' => by
        rw [hbwd_zero C m x σ (hzero' σ hσ hσ'), zero_smul]
  have hbwd_mem : ∀ u : Fin n → ℝ, bwdVec u ∈ emb.Φ '' openStarSimplex gt τ₀ := by
    intro u
    by_cases hu : u = 0
    · rw [hu]
      have : bwdVec 0 = mct.p := by dsimp only [bwdVec]; rw [dif_neg (not_not.mpr rfl)]
      rw [this]
      exact ⟨mct.x0, mct.x0_mem, mct.Φ_x0⟩
    · obtain ⟨C, hC, x, hxp, hxsum⟩ := mct.rn_cover u hu
      let m := Nat.floor ‖u‖
      have hunorm : ∑ σ ∈ C, x σ = ‖u‖ := by
        rw [← hxsum]; exact (mct.q_norm_sum C hC x fun σ hσ => (hxp σ hσ).le).symm
      have hlo : (m : ℝ) ≤ ∑ σ ∈ C, x σ := hunorm ▸ Nat.floor_le (norm_nonneg u)
      have hhi : ∑ σ ∈ C, x σ ≤ (m : ℝ) + 1 := hunorm ▸ (Nat.lt_floor_add_one ‖u‖).le
      rw [← hxsum, hbwd_eq_shell C hC m x (fun σ hσ => (hxp σ hσ).le) hlo hhi]
      have hsum_le := (hbwd_sum (mct.chains_spec C hC).2.1 m (fun σ hσ => (hxp σ hσ).le) hlo hhi).2
      exact mct.star_mem_of_combo C hC _ (fun σ hσ => hbwd_nn C m x σ (hxp σ hσ).le)
        (lt_of_le_of_lt hsum_le (shellRadius_lt_one (m + 1)))
  -- Define fwdMap using Nat.find on shellRadius
  let fwdMap : (ℕ →₀ ℝ) → (Fin n → ℝ) := fun z =>
    if hz : z ∈ emb.Φ '' openStarSimplex gt τ₀ ∧ z ≠ mct.p then
      let C := (mct.star_cover z hz.1 hz.2).choose
      let y := (mct.star_cover z hz.1 hz.2).choose_spec.2.choose
      let hylt : ∑ σ ∈ C, y σ < 1 := (mct.star_cover z hz.1 hz.2).choose_spec.2.choose_spec.2.1
      let m := Nat.find (exists_shellRadius_gt hylt) - 1
      ∑ σ ∈ C, shellFwdCoord C m y σ • mct.q σ
    else 0
  have hfwd_eq_shell : ∀ C ∈ mct.chains, ∀ (m : ℕ), ∀ y : (Fin mct.M → Ordering) → ℝ,
      (∀ σ ∈ C, 0 ≤ y σ) → shellRadius m ≤ ∑ σ ∈ C, y σ → ∑ σ ∈ C, y σ ≤ shellRadius (m + 1) →
      fwdMap (mct.p + ∑ σ ∈ C, y σ • (mct.v σ - mct.p)) =
        ∑ σ ∈ C, shellFwdCoord C m y σ • mct.q σ := by
    intro C hC m y hynn hlo hhi
    set z := mct.p + ∑ σ ∈ C, y σ • (mct.v σ - mct.p)
    have hz_mem : z ∈ emb.Φ '' openStarSimplex gt τ₀ :=
      mct.star_mem_of_combo C hC y hynn (lt_of_le_of_lt hhi (shellRadius_lt_one (m + 1)))
    by_cases hzp : z = mct.p
    · have hsum_vec0 : ∑ σ ∈ C, y σ • (mct.v σ - mct.p) = 0 := by
        have : mct.p + ∑ σ ∈ C, y σ • (mct.v σ - mct.p) = mct.p := hzp
        exact add_left_cancel (this.trans (add_zero mct.p).symm)
      have hlin := (Fintype.linearIndependent_iff.mp (mct.v_linIndep C hC))
        (fun σ : C => y σ.1) ((Finset.sum_attach C (fun σ => y σ • (mct.v σ - mct.p))).trans hsum_vec0)
      have hy0 : ∀ σ ∈ C, y σ = 0 := fun σ hσ => hlin ⟨σ, hσ⟩
      have h0 : ∑ σ ∈ C, shellFwdCoord C m y σ • mct.q σ = 0 :=
        Finset.sum_eq_zero fun σ hσ => by rw [hfwd_zero C m y σ (hy0 σ hσ), zero_smul]
      rw [h0]
      dsimp only [fwdMap]
      rw [dif_neg (fun h => h.2 hzp)]
    · dsimp only [fwdMap]
      rw [dif_pos ⟨hz_mem, hzp⟩]
      set C0 := (mct.star_cover z hz_mem hzp).choose
      have hC0 : C0 ∈ mct.chains := (mct.star_cover z hz_mem hzp).choose_spec.1
      set y0 := (mct.star_cover z hz_mem hzp).choose_spec.2.choose
      have hy0p : ∀ σ ∈ C0, 0 < y0 σ := (mct.star_cover z hz_mem hzp).choose_spec.2.choose_spec.1
      have hy0lt : ∑ σ ∈ C0, y0 σ < 1 := (mct.star_cover z hz_mem hzp).choose_spec.2.choose_spec.2.1
      have hy0sum : mct.p + ∑ σ ∈ C0, y0 σ • (mct.v σ - mct.p) = z :=
        (mct.star_cover z hz_mem hzp).choose_spec.2.choose_spec.2.2
      let C' := C.filter (fun σ => 0 < y σ)
      have hsub' : C' ⊆ C := Finset.filter_subset _ C
      have hzero' : ∀ σ ∈ C, σ ∉ C' → y σ = 0 := fun σ hσ hσ' =>
        le_antisymm (not_lt.mp fun hp => hσ' (Finset.mem_filter.mpr ⟨hσ, hp⟩)) (hynn σ hσ)
      have hsum' : ∑ σ ∈ C', y σ • (mct.v σ - mct.p) = ∑ σ ∈ C, y σ • (mct.v σ - mct.p) :=
        Finset.sum_subset hsub' fun σ hσ hσ' => by rw [hzero' σ hσ hσ', zero_smul]
      have hne' : C'.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum'
        exact hzp (by dsimp only [z]; rw [← hsum', add_zero])
      have hC' : C' ∈ mct.chains := mct.chains_down C hC C' hsub' hne'
      have hSy' : ∑ σ ∈ C', y σ = ∑ σ ∈ C, y σ := Finset.sum_subset hsub' hzero'
      have ⟨hCeq, hyeq⟩ := mct.star_unique C0 hC0 C' hC' y0 y hy0p hy0lt
        (fun σ hσ => (Finset.mem_filter.mp hσ).2) (hSy'.symm ▸ lt_of_le_of_lt hhi (shellRadius_lt_one (m + 1)))
        (add_left_cancel (hy0sum.trans (by dsimp only [z]; rw [← hsum'])))
      -- Compare m0 := Nat.find (exists_shellRadius_gt hy0lt) - 1 with m
      let k0 := Nat.find (exists_shellRadius_gt hy0lt)
      have hk0_gt : ∑ σ ∈ C0, y0 σ < shellRadius k0 := Nat.find_spec (exists_shellRadius_gt hy0lt)
      have hSy0_eq : ∑ σ ∈ C0, y0 σ = ∑ σ ∈ C, y σ := by
        rw [← hSy', hCeq]; exact Finset.sum_congr rfl fun σ hσ => hyeq σ (hCeq ▸ hσ)
      have hk0_pos : 1 ≤ k0 := by
        by_contra hlt1
        have hk0 : k0 = 0 := by omega
        rw [hk0, shellRadius_zero] at hk0_gt
        have hpos0 : 0 < ∑ σ ∈ C0, y0 σ := Finset.sum_pos hy0p (mct.chains_spec C0 hC0).1
        linarith
      let m0 := k0 - 1
      have hk0_eq : m0 + 1 = k0 := Nat.sub_add_cancel hk0_pos
      have hm0_lt : ∑ σ ∈ C, y σ < shellRadius (m0 + 1) := by rwa [← hSy0_eq, hk0_eq]
      have hm0_ge : shellRadius m0 ≤ ∑ σ ∈ C, y σ := by
        have hlt_k0 : m0 < k0 := by omega
        have hnot := Nat.find_min (exists_shellRadius_gt hy0lt) hlt_k0
        rw [hSy0_eq] at hnot
        exact le_of_not_gt hnot
      have hm_cases : m0 = m ∨ (m0 = m + 1 ∧ ∑ σ ∈ C, y σ = shellRadius (m + 1)) := by
        have h1 : m < m0 + 1 := shellRadius_strictMono.lt_iff_lt.mp (lt_of_le_of_lt hlo hm0_lt)
        have h2 : m0 ≤ m + 1 := shellRadius_strictMono.le_iff_le.mp (le_trans hm0_ge hhi)
        rcases eq_or_lt_of_le (show m ≤ m0 by omega) with rfl | hlt
        · exact Or.inl rfl
        · have heq : m0 = m + 1 := by omega
          exact Or.inr ⟨heq, le_antisymm hhi (heq ▸ hm0_ge)⟩
      have hC0_eq : ∑ σ ∈ C0, shellFwdCoord C0 m0 y0 σ • mct.q σ =
          ∑ σ ∈ C', shellFwdCoord C' m0 y σ • mct.q σ := by
        rw [hCeq]
        refine Finset.sum_congr rfl fun σ hσ => ?_
        congr 1
        dsimp only [shellFwdCoord, staircaseTransfer, staircasePrefixLo]
        have hS_eq : ∑ τ ∈ C', y0 τ = ∑ τ ∈ C', y τ :=
          Finset.sum_congr rfl fun τ hτ => hyeq τ (hCeq.symm ▸ hτ)
        have hplo_eq : ∑ τ ∈ C'.filter (fun τ => signCard τ < signCard σ), y0 τ =
            ∑ τ ∈ C'.filter (fun τ => signCard τ < signCard σ), y τ :=
          Finset.sum_congr rfl fun τ hτ => hyeq τ (hCeq.symm ▸ (Finset.mem_filter.mp hτ).1)
        rw [hS_eq, hplo_eq, hyeq σ (hCeq.symm ▸ hσ)]
      change ∑ σ ∈ C0, shellFwdCoord C0 m0 y0 σ • mct.q σ = _
      rw [hC0_eq]
      have hm_eq : ∑ σ ∈ C', shellFwdCoord C' m0 y σ • mct.q σ =
          ∑ σ ∈ C', shellFwdCoord C' m y σ • mct.q σ := by
        rcases hm_cases with hmeq | ⟨hmeq, hS_eq⟩
        · rw [hmeq]
        · rw [hmeq]
          refine Finset.sum_congr rfl fun σ hσ => ?_
          rw [← hfwd_bdry m (fun τ hτ => (Finset.mem_filter.mp hτ).2.le) (hSy'.trans hS_eq) σ hσ]
      rw [hm_eq]
      refine (Finset.sum_congr rfl fun σ _ => by rw [← hfwd_sub hsub' m y hzero' σ]).trans ?_
      exact Finset.sum_subset hsub' fun σ hσ hσ' => by
        rw [hfwd_zero C m y σ (hzero' σ hσ hσ'), zero_smul]
  have hfwd_bwd : ∀ u : Fin n → ℝ, fwdMap (bwdVec u) = u := by
    intro u
    by_cases hu : u = 0
    · rw [hu]
      have hb0 : bwdVec 0 = mct.p := by dsimp only [bwdVec]; rw [dif_neg (not_not.mpr rfl)]
      rw [hb0]; dsimp only [fwdMap]; rw [dif_neg (fun h => h.2 rfl)]
    · obtain ⟨C, hC, x, hxp, hxsum⟩ := mct.rn_cover u hu
      let m := Nat.floor ‖u‖
      have hunorm : ∑ σ ∈ C, x σ = ‖u‖ := by
        rw [← hxsum]; exact (mct.q_norm_sum C hC x fun σ hσ => (hxp σ hσ).le).symm
      have hlo : (m : ℝ) ≤ ∑ σ ∈ C, x σ := hunorm ▸ Nat.floor_le (norm_nonneg u)
      have hhi : ∑ σ ∈ C, x σ ≤ (m : ℝ) + 1 := hunorm ▸ (Nat.lt_floor_add_one ‖u‖).le
      rw [← hxsum, hbwd_eq_shell C hC m x (fun σ hσ => (hxp σ hσ).le) hlo hhi]
      have hS := hbwd_sum (mct.chains_spec C hC).2.1 m (fun σ hσ => (hxp σ hσ).le) hlo hhi
      rw [hfwd_eq_shell C hC m _ (fun σ hσ => hbwd_nn C m x σ (hxp σ hσ).le) hS.1 hS.2]
      exact Finset.sum_congr rfl fun σ hσ => by
        rw [hfwd_bwd_coord (mct.chains_spec C hC).2.1 m (fun τ hτ => (hxp τ hτ).le) hlo hhi σ hσ]
  have hbwd_fwd : ∀ z ∈ emb.Φ '' openStarSimplex gt τ₀, bwdVec (fwdMap z) = z := by
    intro z hz
    by_cases hzp : z = mct.p
    · rw [hzp]
      have hf0 : fwdMap mct.p = 0 := by dsimp only [fwdMap]; rw [dif_neg (fun h => h.2 rfl)]
      rw [hf0]; dsimp only [bwdVec]; rw [dif_neg (not_not.mpr rfl)]
    · obtain ⟨C, hC, y, hyp, hylt, hysum⟩ := mct.star_cover z hz hzp
      let k0 := Nat.find (exists_shellRadius_gt hylt)
      have hk0_gt : ∑ σ ∈ C, y σ < shellRadius k0 := Nat.find_spec (exists_shellRadius_gt hylt)
      have hk0_pos : 1 ≤ k0 := by
        by_contra hlt1
        have hk0 : k0 = 0 := by omega
        rw [hk0, shellRadius_zero] at hk0_gt
        have hpos : 0 < ∑ σ ∈ C, y σ := Finset.sum_pos hyp (mct.chains_spec C hC).1
        linarith
      let m := k0 - 1
      have hm1 : m + 1 = k0 := Nat.sub_add_cancel hk0_pos
      have hlo : shellRadius m ≤ ∑ σ ∈ C, y σ :=
        le_of_not_gt (Nat.find_min (exists_shellRadius_gt hylt) (by omega))
      have hhi : ∑ σ ∈ C, y σ ≤ shellRadius (m + 1) := (hm1.symm ▸ hk0_gt).le
      rw [← hysum, hfwd_eq_shell C hC m y (fun σ hσ => (hyp σ hσ).le) hlo hhi]
      have hS_fwd : (m : ℝ) ≤ ∑ σ ∈ C, shellFwdCoord C m y σ ∧
          ∑ σ ∈ C, shellFwdCoord C m y σ ≤ (m : ℝ) + 1 := by
        dsimp only [shellFwdCoord]
        split_ifs with hm0
        · rw [hm0, ← Finset.mul_sum]
          rw [hm0, shellRadius_zero] at hlo
          rw [hm0, zero_add, shellRadius_one] at hhi
          simp only [Nat.cast_zero, zero_add]; constructor <;> linarith
        · have hm1' : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
          exact staircaseTransfer_sum_mem_Icc (mct.chains_spec C hC).2.1
            (shellRadius_pos hm1') (shellRadius_lt_succ m) (by linarith) hlo hhi
      rw [hbwd_eq_shell C hC m _ (fun σ hσ => (hfwd_pos C m y σ (hyp σ hσ)).le) hS_fwd.1 hS_fwd.2]
      congr 1
      exact Finset.sum_congr rfl fun σ hσ => by
        rw [hbwd_fwd_coord (mct.chains_spec C hC).2.1 m (fun τ hτ => (hyp τ hτ).le) hlo hhi σ hσ]
  -- Prove IsPLOn (fun u => fun i : Fin mct.D => bwdVec u i.val) Set.univ
  have hchains_ne : mct.chains.Nonempty := by
    let u1 : Fin n → ℝ := fun _ => 1
    have hu1 : u1 ≠ 0 := fun h => by
      have := congr_fun h ⟨0, hn⟩
      exact one_ne_zero this
    obtain ⟨C, hC, _, _, _⟩ := mct.rn_cover u1 hu1
    exact ⟨C, hC⟩
  choose gq hgqT hgq_iff using fun C : mct.chains =>
    simplicial_cone_exists_leftInverse (mct.q_linIndep C.1 C.2)
  let πD : (ℕ →₀ ℝ) →ₗ[ℝ] (Fin mct.D → ℝ) :=
    { toFun := fun z i => z i.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hPL_bwd : IsPLOn (fun u => πD (bwdVec u)) Set.univ := by
    refine isPLOn_of_finite_polyhedra_cover fun u0 _ => ?_
    let Mu : ℕ := Nat.floor ‖u0‖ + 2
    let Idx := Fin Mu × mct.chains
    let eIdx : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
    let P_of : Idx → Set (Fin n → ℝ) := fun idx =>
      {u : Fin n → ℝ |
        (∑ σ : idx.2.1, gq idx.2 (u - 0) σ • mct.q σ.1 = u - 0) ∧
        (∀ σ : idx.2.1, 0 ≤ gq idx.2 (u - 0) σ) ∧
        (idx.1.1 : ℝ) ≤ ∑ σ : idx.2.1, gq idx.2 (u - 0) σ ∧
        ∑ σ : idx.2.1, gq idx.2 (u - 0) σ ≤ (idx.1.1 : ℝ) + 1}
    let g_of : Idx → (Fin n → ℝ) → (Fin mct.D → ℝ) := fun idx u =>
      πD mct.p + ∑ σ : idx.2.1, shellBwdCoord idx.2.1 idx.1.1
        (fun τ => if h : τ ∈ idx.2.1 then gq idx.2 u ⟨τ, h⟩ else 0) σ.1 • πD (mct.v σ.1 - mct.p)
    refine ⟨Fintype.card Idx, fun k => P_of (eIdx.symm k), fun k => g_of (eIdx.symm k),
      ?_, ?_, fun _ => Set.subset_univ _, ?_, ?_⟩
    · intro k
      exact isClosedPolyhedron_cone_shell (fun σ : (eIdx.symm k).2.1 => mct.q σ.1)
        (gq (eIdx.symm k).2) 0 ((eIdx.symm k).1.1 : ℝ) (((eIdx.symm k).1.1 : ℝ) + 1)
    · refine Filter.mem_of_superset (Metric.closedBall_mem_nhds u0 zero_lt_one) fun u hu => ?_
      have hunorm_lt : ‖u‖ < (Mu : ℝ) := by
        have hd : ‖u - u0‖ ≤ 1 := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hu
        have htri : ‖u‖ ≤ ‖u0‖ + 1 := by
          have := norm_add_le (u - u0) u0
          rw [sub_add_cancel] at this; linarith
        have hfl : ‖u0‖ < (Nat.floor ‖u0‖ : ℝ) + 1 := Nat.lt_floor_add_one ‖u0‖
        dsimp only [Mu]; push_cast; linarith
      by_cases hu0 : u = 0
      · obtain ⟨C0, hC0⟩ := hchains_ne
        have hMu_pos : 0 < Mu := by dsimp only [Mu]; omega
        refine Set.mem_iUnion.mpr ⟨eIdx (⟨0, hMu_pos⟩, ⟨C0, hC0⟩), ?_⟩
        rw [Equiv.symm_apply_apply]
        simp only [P_of, Set.mem_ofPred_eq]
        rw [hu0, sub_zero, map_zero]
        simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, le_refl, Nat.cast_zero,
          zero_add, zero_le_one, and_self, implies_true]
      · obtain ⟨C, hC, x, hxp, hxsum⟩ := mct.rn_cover u hu0
        let m := Nat.floor ‖u‖
        have hm_lt : m < Mu := by
          have : (m : ℝ) < (Mu : ℝ) := lt_of_le_of_lt (Nat.floor_le (norm_nonneg u)) hunorm_lt
          exact Nat.cast_lt.mp this
        refine Set.mem_iUnion.mpr ⟨eIdx (⟨m, hm_lt⟩, ⟨C, hC⟩), ?_⟩
        rw [Equiv.symm_apply_apply]
        simp only [P_of, Set.mem_ofPred_eq]
        rw [sub_zero]
        have hgx : gq ⟨C, hC⟩ u = fun σ : C => x σ.1 := by
          have h1 : u = ∑ σ : C, x σ.1 • mct.q σ.1 :=
            hxsum.symm.trans (Finset.sum_attach C (fun σ => x σ • mct.q σ)).symm
          rw [h1]
          exact hgqT ⟨C, hC⟩ (fun σ : C => x σ.1)
        have hS : ∑ σ : C, gq ⟨C, hC⟩ u σ = ‖u‖ := by
          rw [hgx]
          have h1 : ∑ σ : C, x σ.1 = ∑ σ ∈ C, x σ := Finset.sum_attach C x
          rw [h1, ← hxsum]
          exact (mct.q_norm_sum C hC x fun σ hσ => (hxp σ hσ).le).symm
        refine ⟨?_, fun σ => by rw [hgx]; exact (hxp σ.1 σ.2).le, ?_, ?_⟩
        · rw [hgx]
          exact (Finset.sum_attach C (fun σ => x σ • mct.q σ)).trans hxsum
        · rw [hS]; exact Nat.floor_le (norm_nonneg u)
        · rw [hS]; exact (Nat.lt_floor_add_one ‖u‖).le
    · intro k u hu
      set m := (eIdx.symm k).1
      set C := (eIdx.symm k).2
      simp only [P_of, Set.mem_ofPred_eq, sub_zero] at hu
      let x : (Fin mct.M → Ordering) → ℝ := fun τ => if h : τ ∈ C.1 then gq C u ⟨τ, h⟩ else 0
      have hx_sum_vec : ∑ σ ∈ C.1, x σ • mct.q σ = u := by
        rw [← Finset.sum_attach C.1 (fun σ => x σ • mct.q σ)]
        have hcongr : ∑ σ : C.1, x σ.1 • mct.q σ.1 = ∑ σ : C.1, gq C u σ • mct.q σ.1 :=
          Finset.sum_congr rfl fun σ _ => by dsimp only [x]; rw [dif_pos σ.2]
        exact hcongr.trans hu.1
      have hxnn : ∀ σ ∈ C.1, 0 ≤ x σ := fun σ hσ => by
        dsimp only [x]; rw [dif_pos hσ]; exact hu.2.1 ⟨σ, hσ⟩
      have hxS : ∑ σ ∈ C.1, x σ = ∑ σ : C.1, gq C u σ := by
        rw [← Finset.sum_attach C.1 x]
        exact Finset.sum_congr rfl fun σ _ => by dsimp only [x]; rw [dif_pos σ.2]
      have hbwd_u := hbwd_eq_shell C.1 C.2 m.1 x hxnn (hxS.symm ▸ hu.2.2.1) (hxS.symm ▸ hu.2.2.2)
      rw [hx_sum_vec] at hbwd_u
      change πD (bwdVec u) = g_of (eIdx.symm k) u
      rw [hbwd_u, map_add, map_sum]
      dsimp only [g_of]
      congr 1
      rw [← Finset.sum_attach C.1]
      exact Finset.sum_congr rfl fun σ _ => by rw [map_smul]
    · intro k
      set m := (eIdx.symm k).1
      set C := (eIdx.symm k).2
      refine isPLOn_add (isPLOn_const (πD mct.p) isOpen_univ) ?_
      refine isPLOn_finset_sum Finset.univ isOpen_univ (fun σ _ => ?_)
      refine isPLOn_smul_vec (πD (mct.v σ.1 - mct.p)) ?_
      have hcoord_pl : ∀ τ : Fin mct.M → Ordering,
          IsPLOn (fun u => if h : τ ∈ C.1 then gq C u ⟨τ, h⟩ else 0) Set.univ := by
        intro τ
        by_cases h : τ ∈ C.1
        · simp only [dif_pos h]
          exact isPLOn_affine ((LinearMap.proj (R := ℝ) (⟨τ, h⟩ : C.1)).comp (gq C)).toAffineMap isOpen_univ
        · simp only [dif_neg h]
          exact isPLOn_const 0 isOpen_univ
      change IsPLOn (fun u => shellBwdCoord C.1 m.1
        (fun τ => if h : τ ∈ C.1 then gq C u ⟨τ, h⟩ else 0) σ.1) Set.univ
      by_cases hm : m.1 = 0
      · simp only [shellBwdCoord, hm, ↓reduceIte]
        simpa only [smul_eq_mul] using isPLOn_smul_const (1 / 2 : ℝ) (hcoord_pl σ.1)
      · simp only [shellBwdCoord, hm, ↓reduceIte]
        exact isPLOn_staircaseTransfer C.1 (m.1 : ℝ) ((m.1 : ℝ) + 1)
          (shellRadius m.1) (shellRadius (m.1 + 1)) _ hcoord_pl σ.1
  exact ⟨{
    bwdVec := bwdVec
    fwdMap := fwdMap
    bwdVec_mem := hbwd_mem
    fwd_bwd := hfwd_bwd
    bwd_fwd := hbwd_fwd
    isPLOn_pi_bwdVec := hPL_bwd
    fwdMap_eq_on_shell := hfwd_eq_shell
  }⟩

/-- Every open star `openStarSimplex gt τ₀` (`τ₀ ∈ gt.K.faces`) is PL-isomorphic to `ℝ^n` when `0 < n`. -/
lemma openStar_structomorph_rn {n : ℕ} (hn : 0 < n) {X : Type*} [TopologicalSpace X]
    [T2Space X] [ChartedSpace (Fin n → ℝ) X] [HasGroupoid X (plGroupoid n)]
    {emb : ProperPLEmbedding n X} (gt : GlobalTriangulation emb)
    {τ₀ : Finset (ℕ →₀ ℝ)} (hτ₀ : τ₀ ∈ gt.K.faces)
    (hopen : IsOpen (openStarSimplex gt τ₀)) :
    Nonempty (Structomorph (plGroupoid n)
      (⟨openStarSimplex gt τ₀, hopen⟩ : TopologicalSpace.Opens X) (Fin n → ℝ)) := by
  classical
  obtain ⟨mct⟩ := exists_matchingConeTriangulation gt hτ₀
  obtain ⟨sbd⟩ := exists_shellBijectionData hn mct
  let U : TopologicalSpace.Opens X := ⟨openStarSimplex gt τ₀, hopen⟩
  let πD : (ℕ →₀ ℝ) →ₗ[ℝ] (Fin mct.D → ℝ) :=
    { toFun := fun z i => z i.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let ιD : (Fin mct.D → ℝ) →ₗ[ℝ] (ℕ →₀ ℝ) :=
    { toFun := fun w => ∑ i : Fin mct.D, Finsupp.single i.val (w i)
      map_add' := fun w₁ w₂ => by
        simp only [Pi.add_apply, Finsupp.single_add, Finset.sum_add_distrib]
      map_smul' := fun r w => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => (Finsupp.smul_single r i.val (w i)).symm }
  have hιπ : ∀ z : ℕ →₀ ℝ, (∀ t, mct.D ≤ t → z t = 0) → ιD (πD z) = z := by
    intro z hvan
    ext t
    change (∑ i : Fin mct.D, Finsupp.single i.val (z i.val)) t = z t
    rw [Finsupp.finsetSum_apply]
    by_cases ht : t < mct.D
    · rw [Finset.sum_eq_single ⟨t, ht⟩]
      · exact Finsupp.single_eq_same
      · intro i _ hne
        exact Finsupp.single_eq_of_ne (fun h => hne (Fin.ext h.symm))
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [hvan t (not_lt.mp ht)]
      refine Finset.sum_eq_zero fun i _ => ?_
      exact Finsupp.single_eq_of_ne (by omega)
  -- Pointwise bijection H : X → Fin n → ℝ and Hinv : Fin n → ℝ → U
  let H : X → (Fin n → ℝ) := fun x => sbd.fwdMap (emb.Φ x)
  let HinvX : (Fin n → ℝ) → X := fun u => (sbd.bwdVec_mem u).choose
  have hHinvX_mem : ∀ u, HinvX u ∈ openStarSimplex gt τ₀ := fun u => (sbd.bwdVec_mem u).choose_spec.1
  have hHinvX_Φ : ∀ u, emb.Φ (HinvX u) = sbd.bwdVec u := fun u => (sbd.bwdVec_mem u).choose_spec.2
  let Hinv : (Fin n → ℝ) → U := fun u => ⟨HinvX u, hHinvX_mem u⟩
  have hleft : ∀ x : U, Hinv (H (x : X)) = x := by
    intro x
    apply Subtype.ext
    apply emb.injective
    change emb.Φ (HinvX (sbd.fwdMap (emb.Φ x.1))) = emb.Φ x.1
    rw [hHinvX_Φ, sbd.bwd_fwd (emb.Φ x.1) ⟨x.1, x.2, rfl⟩]
  have hright : ∀ u : Fin n → ℝ, H (Hinv u : X) = u := by
    intro u
    change sbd.fwdMap (emb.Φ (HinvX u)) = u
    rw [hHinvX_Φ, sbd.fwd_bwd u]
  -- Continuity of Hinv via compactness of sublevel SM
  have hHinvX_cont : Continuous HinvX := by
    rw [continuous_iff_isClosed]
    intro F hFclosed
    let SM : Set X := {x : X | emb.Φ x 0 ≤ (mct.M0 : ℝ) + 1}
    have hSM_comp : IsCompact SM := emb.isCompact_sublevel ((mct.M0 : ℝ) + 1)
    have hπΦ_cont : Continuous (fun x : X => πD (emb.Φ x)) :=
      continuous_pi fun i => (emb.coord_pl i.val).1
    have hIm_closed : IsClosed ((fun x : X => πD (emb.Φ x)) '' (SM ∩ F)) :=
      ((hSM_comp.inter_right hFclosed).image hπΦ_cont).isClosed
    have hpre_eq : HinvX ⁻¹' F =
        (fun u => πD (sbd.bwdVec u)) ⁻¹' ((fun x : X => πD (emb.Φ x)) '' (SM ∩ F)) := by
      ext u
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_inter_iff]
      constructor
      · intro huF
        exact ⟨HinvX u, ⟨mct.star_sub_sublevel (HinvX u) (hHinvX_mem u), huF⟩,
          congr_arg πD (hHinvX_Φ u)⟩
      · rintro ⟨x, ⟨hxSM, hxF⟩, hπeq⟩
        have hΦeq : emb.Φ (HinvX u) = emb.Φ x := by
          ext t
          by_cases ht : t < mct.D
          · rw [hHinvX_Φ u]
            exact (congr_fun hπeq ⟨t, ht⟩).symm
          · have hD : emb.sliceDim mct.M0 ≤ t := mct.D_eq ▸ not_lt.mp ht
            rw [emb.slice_vanish mct.M0 (HinvX u) (mct.star_sub_sublevel _ (hHinvX_mem u)) t hD,
              emb.slice_vanish mct.M0 x hxSM t hD]
        exact (emb.injective hΦeq).symm ▸ hxF
    rw [hpre_eq]
    have hcont_bwd : Continuous (fun u => πD (sbd.bwdVec u)) :=
      continuousOn_univ.mp (isPLOn_continuousOn sbd.isPLOn_pi_bwdVec)
    exact hIm_closed.preimage hcont_bwd
  have hHinv_cont : Continuous Hinv := hHinvX_cont.subtype_mk _
  -- Linear independence of πD (mct.v σ - mct.p) and left inverses gv
  have hvπ_linIndep : ∀ C : mct.chains, LinearIndependent ℝ (fun σ : C.1 => πD (mct.v σ.1 - mct.p)) := by
    intro C
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have hsum0 : ∑ σ : C.1, a σ • (mct.v σ.1 - mct.p) = 0 := by
      have hvan : ∀ t, mct.D ≤ t → (∑ σ : C.1, a σ • (mct.v σ.1 - mct.p)) t = 0 := by
        intro t ht
        rw [Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun σ _ => ?_
        rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.sub_apply,
          mct.v_vanish σ.1 ((mct.chains_spec C.1 C.2).2.2 σ.1 σ.2) t ht,
          mct.p_vanish t ht, sub_self, mul_zero]
      have hπ0 : πD (∑ σ : C.1, a σ • (mct.v σ.1 - mct.p)) = 0 := by
        rw [map_sum]; simpa only [map_smul] using ha
      rw [← hιπ _ hvan, hπ0, map_zero]
    exact (Fintype.linearIndependent_iff.mp (mct.v_linIndep C.1 C.2)) a hsum0
  choose gv hgvT hgv_iff using fun C : mct.chains =>
    simplicial_cone_exists_leftInverse (hvπ_linIndep C)
  have hchains_ne : mct.chains.Nonempty := by
    let u1 : Fin n → ℝ := fun _ => 1
    have hu1 : u1 ≠ 0 := fun h => one_ne_zero (congr_fun h ⟨0, hn⟩)
    obtain ⟨C, hC, _, _, _⟩ := mct.rn_cover u1 hu1
    exact ⟨C, hC⟩
  -- Forward PL condition hfwd
  have hfwd : ∀ x : U, IsPLOn (fun v => H ((chartAt (Fin n → ℝ) (x : X)).symm v))
      ((chartAt (Fin n → ℝ) (x : X)).target ∩
        (chartAt (Fin n → ℝ) (x : X)).symm ⁻¹' (U : Set X)) := by
    intro x
    let e := chartAt (Fin n → ℝ) (x : X)
    let Dom : Set (Fin n → ℝ) := e.target ∩ e.symm ⁻¹' (U : Set X)
    have hDom_open : IsOpen Dom :=
      e.continuousOn_invFun.isOpen_inter_preimage e.open_target hopen
    let gΦ : (Fin n → ℝ) → (Fin mct.D → ℝ) := fun v => πD (emb.Φ (e.symm v))
    have hgΦ_pl : IsPLOn gΦ e.target :=
      isPLOn_pi e.open_target fun i : Fin mct.D => (emb.coord_pl i.val).2 x.1
    refine isPLOn_of_finite_polyhedra_cover fun v0 hv0 => ?_
    let y0 : X := e.symm v0
    have hy0U : y0 ∈ openStarSimplex gt τ₀ := hv0.2
    -- Choose shell upper bound My for emb.Φ y0
    have hMy_ex : ∃ My : ℕ,
        πD (emb.Φ y0) ∉ ⋃ C ∈ mct.chains,
          (fun w : C → ℝ => πD mct.p + ∑ σ : C, w σ • πD (mct.v σ.1 - mct.p)) ''
            {w : C → ℝ | (∀ σ, 0 ≤ w σ) ∧ shellRadius (My + 1) ≤ ∑ σ, w σ ∧ ∑ σ, w σ ≤ 1} := by
      have hbound : ∃ My : ℕ, ∀ C ∈ mct.chains, ∀ w : C → ℝ,
          (∀ σ, 0 ≤ w σ) → ∑ σ, w σ < 1 →
          mct.p + ∑ σ : C, w σ • (mct.v σ.1 - mct.p) = emb.Φ y0 →
          ∑ σ, w σ < shellRadius (My + 1) := by
        by_cases hy0p : emb.Φ y0 = mct.p
        · refine ⟨0, fun C hC w _ _ hsum => ?_⟩
          have h0 : ∑ σ : C, w σ • (mct.v σ.1 - mct.p) = 0 :=
            add_left_cancel (hsum.trans (hy0p.trans (add_zero mct.p).symm))
          have hw0 := (Fintype.linearIndependent_iff.mp (mct.v_linIndep C hC)) w h0
          have : ∑ σ : C, w σ = 0 := Finset.sum_eq_zero fun σ _ => hw0 σ
          rw [this, shellRadius_one]; norm_num
        · obtain ⟨C0, hC0, w0, hw0p, hw0lt, hw0sum⟩ := mct.star_cover (emb.Φ y0) ⟨y0, hy0U, rfl⟩ hy0p
          obtain ⟨My, hMy⟩ := exists_shellRadius_gt hw0lt
          refine ⟨My, fun C hC w hwnn hwlt hsum => ?_⟩
          let C' := C.filter (fun σ => 0 < if h : σ ∈ C then w ⟨σ, h⟩ else 0)
          have hsub' : C' ⊆ C := Finset.filter_subset _ C
          let wExt : (Fin mct.M → Ordering) → ℝ := fun σ => if h : σ ∈ C then w ⟨σ, h⟩ else 0
          have hzero' : ∀ σ ∈ C, σ ∉ C' → wExt σ = 0 := fun σ hσ hσ' =>
            le_antisymm (not_lt.mp fun hp => hσ' (Finset.mem_filter.mpr ⟨hσ, hp⟩))
              (by dsimp only [wExt]; rw [dif_pos hσ]; exact hwnn ⟨σ, hσ⟩)
          have hsum_eq : ∑ σ ∈ C', wExt σ • (mct.v σ - mct.p) = ∑ σ : C, w σ • (mct.v σ.1 - mct.p) := by
            rw [Finset.sum_subset hsub' fun σ hσ hσ' => by rw [hzero' σ hσ hσ', zero_smul]]
            rw [← Finset.sum_attach C]
            exact Finset.sum_congr rfl fun σ _ => by dsimp only [wExt]; rw [dif_pos σ.2]
          have hne' : C'.Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum_eq
            exact hy0p (hsum.symm.trans (by rw [← hsum_eq, add_zero]))
          have hC' : C' ∈ mct.chains := mct.chains_down C hC C' hsub' hne'
          have hSw' : ∑ σ ∈ C', wExt σ = ∑ σ : C, w σ := by
            rw [Finset.sum_subset hsub' hzero', ← Finset.sum_attach C]
            exact Finset.sum_congr rfl fun σ _ => by dsimp only [wExt]; rw [dif_pos σ.2]
          have ⟨hCeq, hweq⟩ := mct.star_unique C0 hC0 C' hC' w0 wExt hw0p hw0lt
            (fun σ hσ => (Finset.mem_filter.mp hσ).2) (hSw'.symm ▸ hwlt)
            (add_left_cancel (hw0sum.trans (hsum.symm.trans (by rw [hsum_eq]))))
          have hSeq : ∑ σ : C, w σ = ∑ σ ∈ C0, w0 σ := by
            rw [← hSw', ← hCeq]; exact Finset.sum_congr rfl fun σ hσ => (hweq σ hσ).symm
          rw [hSeq]
          exact lt_trans hMy (shellRadius_lt_succ My)
      obtain ⟨My, hMy⟩ := hbound
      refine ⟨My, fun hmem => ?_⟩
      obtain ⟨C, hC, w, ⟨hwnn, hwge, hwle⟩, hπeq⟩ := Set.mem_iUnion₂.mp hmem
      have hvan1 : ∀ t, mct.D ≤ t → (mct.p + ∑ σ : C, w σ • (mct.v σ.1 - mct.p)) t = 0 := by
        intro t ht
        rw [Finsupp.add_apply, mct.p_vanish t ht, zero_add, Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun σ _ => ?_
        rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.sub_apply,
          mct.v_vanish σ.1 ((mct.chains_spec C hC).2.2 σ.1 σ.2) t ht,
          mct.p_vanish t ht, sub_self, mul_zero]
      have hvan2 : ∀ t, mct.D ≤ t → emb.Φ y0 t = 0 := fun t ht =>
        emb.slice_vanish mct.M0 y0 (mct.star_sub_sublevel y0 hy0U) t (mct.D_eq ▸ ht)
      have hπ1 : πD (mct.p + ∑ σ : C, w σ • (mct.v σ.1 - mct.p)) = πD (emb.Φ y0) := by
        rw [map_add, map_sum]; simpa only [map_smul] using hπeq
      have hsum_eq : mct.p + ∑ σ : C, w σ • (mct.v σ.1 - mct.p) = emb.Φ y0 := by
        rw [← hιπ _ hvan1, ← hιπ _ hvan2, hπ1]
      rcases eq_or_lt_of_le hwle with hw1 | hwlt
      · let wExt : (Fin mct.M → Ordering) → ℝ := fun σ => if h : σ ∈ C then w ⟨σ, h⟩ else 0
        have h1 : ∑ σ ∈ C, wExt σ = 1 := by
          rw [← Finset.sum_attach C]
          exact (Finset.sum_congr rfl fun σ _ => by dsimp only [wExt]; rw [dif_pos σ.2]).trans hw1
        have h2 : mct.p + ∑ σ ∈ C, wExt σ • (mct.v σ - mct.p) = emb.Φ y0 := by
          rw [← hsum_eq]; congr 1; rw [← Finset.sum_attach C]
          exact Finset.sum_congr rfl fun σ _ => by dsimp only [wExt]; rw [dif_pos σ.2]
        exact mct.star_notMem_of_sum_one C hC wExt
          (fun σ hσ => by dsimp only [wExt]; rw [dif_pos hσ]; exact hwnn ⟨σ, hσ⟩) h1
          (h2.symm ▸ ⟨y0, hy0U, rfl⟩)
      · have hlt := hMy C hC w hwnn hwlt hsum_eq
        linarith
    obtain ⟨My, hMy⟩ := hMy_ex
    let Kge : Set (Fin mct.D → ℝ) :=
      ⋃ C ∈ mct.chains,
        (fun w : C → ℝ => πD mct.p + ∑ σ : C, w σ • πD (mct.v σ.1 - mct.p)) ''
          {w : C → ℝ | (∀ σ, 0 ≤ w σ) ∧ shellRadius (My + 1) ≤ ∑ σ, w σ ∧ ∑ σ, w σ ≤ 1}
    have hKge_closed : IsClosed Kge := by
      have hcomp : IsCompact Kge := by
        refine mct.chains.isCompact_biUnion fun C _ => ?_
        have hScomp : IsCompact {w : C → ℝ |
            (∀ σ, 0 ≤ w σ) ∧ shellRadius (My + 1) ≤ ∑ σ, w σ ∧ ∑ σ, w σ ≤ 1} := by
          have hsub : {w : C → ℝ |
              (∀ σ, 0 ≤ w σ) ∧ shellRadius (My + 1) ≤ ∑ σ, w σ ∧ ∑ σ, w σ ≤ 1} ⊆
              Set.pi Set.univ fun _ : C => Set.Icc (0 : ℝ) 1 := by
            intro w ⟨hwnn, _, hwle⟩ σ _
            refine ⟨hwnn σ, ?_⟩
            calc w σ ≤ ∑ τ : C, w τ :=
                  Finset.single_le_sum (fun τ _ => hwnn τ) (Finset.mem_univ σ)
              _ ≤ 1 := hwle
          have hcl : IsClosed {w : C → ℝ |
              (∀ σ, 0 ≤ w σ) ∧ shellRadius (My + 1) ≤ ∑ σ, w σ ∧ ∑ σ, w σ ≤ 1} := by
            have h1 : IsClosed {w : C → ℝ | ∀ σ, 0 ≤ w σ} := by
              rw [show {w : C → ℝ | ∀ σ, 0 ≤ w σ} = ⋂ σ : C, {w | 0 ≤ w σ} by ext; simp]
              exact isClosed_iInter fun σ => isClosed_le continuous_const (continuous_apply σ)
            have hsum_cont : Continuous (fun w : C → ℝ => ∑ σ : C, w σ) :=
              continuous_finsetSum _ fun σ _ => continuous_apply σ
            exact h1.inter ((isClosed_le continuous_const hsum_cont).inter
              (isClosed_le hsum_cont continuous_const))
          exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hcl hsub
        have hmap_cont : Continuous (fun w : C → ℝ => πD mct.p + ∑ σ : C, w σ • πD (mct.v σ.1 - mct.p)) :=
          continuous_const.add (continuous_finsetSum _ fun σ _ =>
            (continuous_apply σ).smul continuous_const)
        exact hScomp.image hmap_cont
      exact hcomp.isClosed
    have hgΦ_cont : ContinuousAt gΦ v0 := isPLOn_continuousAt hgΦ_pl hv0.1
    have hnhds_v0 : Dom ∩ gΦ ⁻¹' Kgeᶜ ∈ nhds v0 :=
      Filter.inter_mem (hDom_open.mem_nhds hv0)
        (hgΦ_cont.preimage_mem_nhds (hKge_closed.isOpen_compl.mem_nhds hMy))
    obtain ⟨δ, hδpos, hδsub⟩ := Metric.mem_nhds_iff.mp hnhds_v0
    let Ball : Set (Fin n → ℝ) := Metric.closedBall v0 (δ / 2)
    have hBall_poly : IsClosedPolyhedron Ball := isClosedPolyhedron_closedBall v0 (half_pos hδpos).le
    have hBall_sub : Ball ⊆ Dom ∩ gΦ ⁻¹' Kgeᶜ :=
      (Metric.closedBall_subset_ball (half_lt_self hδpos)).trans hδsub
    have hBall_nhds : Ball ∈ nhds v0 := Metric.closedBall_mem_nhds v0 (half_pos hδpos)
    obtain ⟨r, Q, A, hQpoly, hQnhds, _, hQeq⟩ := hgΦ_pl v0 hv0.1
    -- Shell-chain prisms Pv m C in Fin mct.D → ℝ
    let Pv : Fin (My + 1) → mct.chains → Set (Fin mct.D → ℝ) := fun m C =>
      {z : Fin mct.D → ℝ |
        (∑ σ : C.1, gv C (z - πD mct.p) σ • πD (mct.v σ.1 - mct.p) = z - πD mct.p) ∧
        (∀ σ : C.1, 0 ≤ gv C (z - πD mct.p) σ) ∧
        shellRadius m.1 ≤ ∑ σ : C.1, gv C (z - πD mct.p) σ ∧
        ∑ σ : C.1, gv C (z - πD mct.p) σ ≤ shellRadius (m.1 + 1)}
    let Gfwd : Fin (My + 1) → mct.chains → (Fin mct.D → ℝ) → (Fin n → ℝ) := fun m C z =>
      ∑ σ : C.1, shellFwdCoord C.1 m.1
        (fun τ => if h : τ ∈ C.1 then gv C (z - πD mct.p) ⟨τ, h⟩ else 0) σ.1 • mct.q σ.1
    let Idx := Fin r × Fin (My + 1) × mct.chains
    let eIdx : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
    refine ⟨Fintype.card Idx,
      fun k => Ball ∩ Q (eIdx.symm k).1 ∩ (A (eIdx.symm k).1) ⁻¹' Pv (eIdx.symm k).2.1 (eIdx.symm k).2.2,
      fun k => fun v => Gfwd (eIdx.symm k).2.1 (eIdx.symm k).2.2 (A (eIdx.symm k).1 v),
      ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      refine isClosedPolyhedron_inter (isClosedPolyhedron_inter hBall_poly (hQpoly _))
        (isClosedPolyhedron_preimage_affine (A _) ?_)
      exact isClosedPolyhedron_cone_shell (fun σ : (eIdx.symm k).2.2.1 => πD (mct.v σ.1 - mct.p))
        (gv (eIdx.symm k).2.2) (πD mct.p)
        (shellRadius (eIdx.symm k).2.1.1) (shellRadius ((eIdx.symm k).2.1.1 + 1))
    · refine Filter.mem_of_superset (Filter.inter_mem hBall_nhds hQnhds) fun v hv => ?_
      obtain ⟨a, hva⟩ := Set.mem_iUnion.mp hv.2
      have hvDom : v ∈ Dom := (hBall_sub hv.1).1
      have hvNotK : gΦ v ∉ Kge := (hBall_sub hv.1).2
      have hAv : A a v = gΦ v := (hQeq a hva).symm
      by_cases hvp : emb.Φ (e.symm v) = mct.p
      · obtain ⟨C0, hC0⟩ := hchains_ne
        refine Set.mem_iUnion.mpr ⟨eIdx (a, ⟨0, Nat.succ_pos My⟩, ⟨C0, hC0⟩), ?_⟩
        rw [Equiv.symm_apply_apply]
        refine ⟨⟨hv.1, hva⟩, ?_⟩
        change A a v ∈ Pv ⟨0, Nat.succ_pos My⟩ ⟨C0, hC0⟩
        rw [hAv]
        simp only [Pv, gΦ, Set.mem_ofPred_eq]
        rw [hvp, sub_self, map_zero]
        simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, le_refl, shellRadius_zero,
          zero_add, shellRadius_one, true_and, implies_true]
        norm_num
      · obtain ⟨C, hC, w, hwp, hwlt, hwsum⟩ :=
          mct.star_cover (emb.Φ (e.symm v)) ⟨e.symm v, hvDom.2, rfl⟩ hvp
        have hw_lt_My : ∑ σ ∈ C, w σ < shellRadius (My + 1) := by
          by_contra hge
          push Not at hge
          apply hvNotK
          refine Set.mem_iUnion₂.mpr ⟨C, hC, fun σ : C => w σ.1, ⟨fun σ => (hwp σ.1 σ.2).le, ?_, ?_⟩, ?_⟩
          · exact (Finset.sum_attach C w).symm ▸ hge
          · exact (Finset.sum_attach C w).symm ▸ hwlt.le
          · dsimp only [gΦ]
            rw [← hwsum, map_add, map_sum, ← Finset.sum_attach C]
            congr 1
        let k0 := Nat.find (exists_shellRadius_gt hwlt)
        have hk0_gt : ∑ σ ∈ C, w σ < shellRadius k0 := Nat.find_spec (exists_shellRadius_gt hwlt)
        have hk0_pos : 1 ≤ k0 := by
          by_contra hlt1
          have hk0 : k0 = 0 := by omega
          rw [hk0, shellRadius_zero] at hk0_gt
          have hpos : 0 < ∑ σ ∈ C, w σ := Finset.sum_pos hwp (mct.chains_spec C hC).1
          linarith
        have hk0_le : k0 ≤ My + 1 := Nat.find_min' (exists_shellRadius_gt hwlt) hw_lt_My
        let m := k0 - 1
        have hm_lt : m < My + 1 := by omega
        have hm1 : m + 1 = k0 := Nat.sub_add_cancel hk0_pos
        have hlo : shellRadius m ≤ ∑ σ ∈ C, w σ :=
          le_of_not_gt (Nat.find_min (exists_shellRadius_gt hwlt) (by omega))
        have hhi : ∑ σ ∈ C, w σ ≤ shellRadius (m + 1) := (hm1.symm ▸ hk0_gt).le
        refine Set.mem_iUnion.mpr ⟨eIdx (a, ⟨m, hm_lt⟩, ⟨C, hC⟩), ?_⟩
        rw [Equiv.symm_apply_apply]
        refine ⟨⟨hv.1, hva⟩, ?_⟩
        change A a v ∈ Pv ⟨m, hm_lt⟩ ⟨C, hC⟩
        rw [hAv]
        simp only [Pv, gΦ, Set.mem_ofPred_eq]
        have hdiff : πD (emb.Φ (e.symm v)) - πD mct.p = ∑ σ : C, w σ.1 • πD (mct.v σ.1 - mct.p) := by
          rw [← hwsum, map_add, add_sub_cancel_left, map_sum, ← Finset.sum_attach C]
          exact Finset.sum_congr rfl fun σ _ => by rw [map_smul]
        have hgw : gv ⟨C, hC⟩ (πD (emb.Φ (e.symm v)) - πD mct.p) = fun σ : C => w σ.1 := by
          rw [hdiff]; exact hgvT ⟨C, hC⟩ (fun σ : C => w σ.1)
        refine ⟨?_, fun σ => by rw [hgw]; exact (hwp σ.1 σ.2).le, ?_, ?_⟩
        · rw [hgw, hdiff]
        · rw [hgw]; exact (Finset.sum_attach C w).symm ▸ hlo
        · rw [hgw]; exact (Finset.sum_attach C w).symm ▸ hhi
    · intro k v hv
      exact (hBall_sub hv.1.1).1
    · intro k v hv
      set a := (eIdx.symm k).1
      set m := (eIdx.symm k).2.1
      set C := (eIdx.symm k).2.2
      have hAv : A a v = gΦ v := (hQeq a hv.1.2).symm
      have hvDom : v ∈ Dom := (hBall_sub hv.1.1).1
      have hPv : gΦ v ∈ Pv m C := hAv ▸ hv.2
      simp only [Pv, gΦ, Set.mem_ofPred_eq] at hPv
      let w : (Fin mct.M → Ordering) → ℝ := fun τ =>
        if h : τ ∈ C.1 then gv C (πD (emb.Φ (e.symm v)) - πD mct.p) ⟨τ, h⟩ else 0
      have hwnn : ∀ σ ∈ C.1, 0 ≤ w σ := fun σ hσ => by
        dsimp only [w]; rw [dif_pos hσ]; exact hPv.2.1 ⟨σ, hσ⟩
      have hwS : ∑ σ ∈ C.1, w σ = ∑ σ : C.1, gv C (πD (emb.Φ (e.symm v)) - πD mct.p) σ := by
        rw [← Finset.sum_attach C.1 w]
        exact Finset.sum_congr rfl fun σ _ => by dsimp only [w]; rw [dif_pos σ.2]
      have hΦeq : mct.p + ∑ σ ∈ C.1, w σ • (mct.v σ - mct.p) = emb.Φ (e.symm v) := by
        have hvan1 : ∀ t, mct.D ≤ t → (mct.p + ∑ σ ∈ C.1, w σ • (mct.v σ - mct.p)) t = 0 := by
          intro t ht
          rw [Finsupp.add_apply, mct.p_vanish t ht, zero_add, Finsupp.finsetSum_apply]
          refine Finset.sum_eq_zero fun σ hσ => ?_
          rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.sub_apply,
            mct.v_vanish σ ((mct.chains_spec C.1 C.2).2.2 σ hσ) t ht,
            mct.p_vanish t ht, sub_self, mul_zero]
        have hvan2 : ∀ t, mct.D ≤ t → emb.Φ (e.symm v) t = 0 := fun t ht =>
          emb.slice_vanish mct.M0 (e.symm v) (mct.star_sub_sublevel (e.symm v) hvDom.2) t
            (mct.D_eq ▸ ht)
        have hπeq : πD (mct.p + ∑ σ ∈ C.1, w σ • (mct.v σ - mct.p)) = πD (emb.Φ (e.symm v)) := by
          rw [map_add, map_sum, ← Finset.sum_attach C.1]
          have h1 : ∑ x ∈ C.1.attach, πD (w x.1 • (mct.v x.1 - mct.p)) =
              ∑ σ : C.1, gv C (πD (emb.Φ (e.symm v)) - πD mct.p) σ • πD (mct.v σ.1 - mct.p) :=
            Finset.sum_congr rfl fun σ _ => by rw [map_smul]; dsimp only [w]; rw [dif_pos σ.2]
          rw [h1, hPv.1, add_sub_cancel]
        rw [← hιπ _ hvan1, ← hιπ _ hvan2, hπeq]
      change sbd.fwdMap (emb.Φ (e.symm v)) = Gfwd m C (A a v)
      rw [← hΦeq, sbd.fwdMap_eq_on_shell C.1 C.2 m.1 w hwnn (hwS.symm ▸ hPv.2.2.1) (hwS.symm ▸ hPv.2.2.2)]
      rw [hAv]
      dsimp only [Gfwd, gΦ]
      exact (Finset.sum_attach C.1 _).symm
    · intro k
      set a := (eIdx.symm k).1
      set m := (eIdx.symm k).2.1
      set C := (eIdx.symm k).2.2
      have hG_pl : IsPLOn (Gfwd m C) Set.univ := by
        refine isPLOn_finset_sum Finset.univ isOpen_univ (fun σ _ => ?_)
        refine isPLOn_smul_vec (mct.q σ.1) ?_
        have hcoord_pl : ∀ τ : Fin mct.M → Ordering,
            IsPLOn (fun z => if h : τ ∈ C.1 then gv C (z - πD mct.p) ⟨τ, h⟩ else 0) Set.univ := by
          intro τ
          by_cases h : τ ∈ C.1
          · simp only [dif_pos h]
            let sh : (Fin mct.D → ℝ) →ᵃ[ℝ] (Fin mct.D → ℝ) :=
              AffineMap.id ℝ (Fin mct.D → ℝ) - AffineMap.const ℝ (Fin mct.D → ℝ) (πD mct.p)
            exact isPLOn_affine
              (((LinearMap.proj (R := ℝ) (⟨τ, h⟩ : C.1)).comp (gv C)).toAffineMap.comp sh) isOpen_univ
          · simp only [dif_neg h]
            exact isPLOn_const 0 isOpen_univ
        by_cases hm : m.1 = 0
        · simp only [shellFwdCoord, hm, ↓reduceIte]
          exact isPLOn_smul_const (2 : ℝ) (hcoord_pl σ.1)
        · simp only [shellFwdCoord, hm, ↓reduceIte]
          exact isPLOn_staircaseTransfer C.1 (shellRadius m.1) (shellRadius (m.1 + 1))
            (m.1 : ℝ) ((m.1 : ℝ) + 1) _ hcoord_pl σ.1
      exact isPLOn_comp (isPLOn_affine (A a) isOpen_univ) hG_pl isOpen_univ
        (fun _ _ => Set.mem_univ _)
  -- Continuity of H : U → Fin n → ℝ follows immediately from hfwd
  have hH_cont : Continuous (fun x : U => H x.1) := by
    rw [continuous_iff_continuousAt]
    intro x
    let e := chartAt (Fin n → ℝ) (x : X)
    have hx_src : x.1 ∈ e.source := mem_chart_source _ x.1
    have hx_dom : e x.1 ∈ e.target ∩ e.symm ⁻¹' (U : Set X) :=
      ⟨e.map_source hx_src, by change e.symm (e x.1) ∈ (U : Set X); rw [e.left_inv hx_src]; exact x.2⟩
    have hcont_chart : ContinuousAt (fun v => H (e.symm v)) (e x.1) :=
      isPLOn_continuousAt (hfwd x) hx_dom
    have he_cont : ContinuousAt (fun y : U => e y.1) x :=
      (e.continuousAt hx_src).comp continuous_subtype_val.continuousAt
    have hcomp : ContinuousAt (fun y : U => H (e.symm (e y.1))) x :=
      ContinuousAt.comp (g := fun v => H (e.symm v)) (f := fun y : U => e y.1) hcont_chart he_cont
    refine hcomp.congr ?_
    have hmem : (fun y : U => y.1) ⁻¹' e.source ∈ nhds x :=
      (e.open_source.preimage continuous_subtype_val).mem_nhds hx_src
    refine Filter.mem_of_superset hmem fun y hy => ?_
    change H (e.symm (e y.1)) = H y.1
    rw [e.left_inv hy]
  -- Backward PL condition hbwd via emb.local_chart_inv and HasGroupoid.compatible
  have hbwd : ∀ x : U, IsPLOn (fun u => chartAt (Fin n → ℝ) (x : X) (HinvX u))
      (HinvX ⁻¹' (chartAt (Fin n → ℝ) (x : X)).source) := by
    intro x
    let e := chartAt (Fin n → ℝ) (x : X)
    refine isPLOn_of_open_cover fun u0 hu0 => ?_
    let y0 : X := HinvX u0
    obtain ⟨ey, Wy, Ly, heyAtlas, hWyOpen, hy0Wy, hWySub, hLy⟩ := emb.local_chart_inv y0
    let V : Set (Fin n → ℝ) := HinvX ⁻¹' (e.source ∩ Wy)
    have hVopen : IsOpen V := (e.open_source.inter hWyOpen).preimage hHinvX_cont
    have hu0V : u0 ∈ V := ⟨hu0, hy0Wy⟩
    have hVsub : V ⊆ HinvX ⁻¹' e.source := fun u hu => hu.1
    refine ⟨V, hVopen, hu0V, hVsub, ?_⟩
    have hcompat : ey.symm ≫ₕ e ∈ plGroupoid n :=
      HasGroupoid.compatible heyAtlas (chart_mem_atlas (Fin n → ℝ) x.1)
    let LyD : (Fin mct.D → ℝ) →ᵃ[ℝ] (Fin n → ℝ) := Ly.comp ιD.toAffineMap
    have hLy_pl : IsPLOn (fun u => LyD (πD (sbd.bwdVec u))) V :=
      isPLOn_mono (isPLOn_comp_affine_left LyD sbd.isPLOn_pi_bwdVec) (Set.subset_univ V) hVopen
    have hmaps : Set.MapsTo (fun u => LyD (πD (sbd.bwdVec u))) V (ey.symm ≫ₕ e).source := by
      intro u hu
      have hvan : ∀ t, mct.D ≤ t → sbd.bwdVec u t = 0 := fun t ht => by
        rw [← hHinvX_Φ u]
        exact emb.slice_vanish mct.M0 (HinvX u) (mct.star_sub_sublevel _ (hHinvX_mem u)) t
          (mct.D_eq ▸ ht)
      have hval : LyD (πD (sbd.bwdVec u)) = ey (HinvX u) := by
        change Ly (ιD (πD (sbd.bwdVec u))) = ey (HinvX u)
        rw [hιπ _ hvan, ← hHinvX_Φ u, hLy (HinvX u) hu.2]
      dsimp only
      rw [hval]
      exact ⟨ey.map_source (hWySub hu.2), by
        change ey.symm (ey (HinvX u)) ∈ e.source
        rw [ey.left_inv (hWySub hu.2)]; exact hu.1⟩
    have hcomp_pl : IsPLOn ((ey.symm ≫ₕ e) ∘ fun u => LyD (πD (sbd.bwdVec u))) V :=
      isPLOn_comp hLy_pl hcompat.1 hVopen hmaps
    refine isPLOn_congr hcomp_pl fun u hu => ?_
    have hvan : ∀ t, mct.D ≤ t → sbd.bwdVec u t = 0 := fun t ht => by
      rw [← hHinvX_Φ u]
      exact emb.slice_vanish mct.M0 (HinvX u) (mct.star_sub_sublevel _ (hHinvX_mem u)) t
        (mct.D_eq ▸ ht)
    have hval : LyD (πD (sbd.bwdVec u)) = ey (HinvX u) := by
      change Ly (ιD (πD (sbd.bwdVec u))) = ey (HinvX u)
      rw [hιπ _ hvan, ← hHinvX_Φ u, hLy (HinvX u) hu.2]
    change e (HinvX u) = e (ey.symm (LyD (πD (sbd.bwdVec u))))
    rw [hval, ey.left_inv (hWySub hu.2)]
  let homeo : U ≃ₜ (Fin n → ℝ) :=
    { toFun := fun x => H x.1
      invFun := Hinv
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hH_cont
      continuous_invFun := hHinv_cont }
  exact ⟨structomorph_of_pl_homeomorph U homeo H (fun _ => rfl) hfwd hbwd⟩

/-! #### Part 1: PL good open covers in all dimensions and arbitrary paracompact PL manifolds -/

/-- Dimension `0`: every singleton is open and PL-isomorphic to `Fin 0 → ℝ`. -/
lemma exists_plGoodOpenCover_zero {X : Type u} [TopologicalSpace X]
    [ChartedSpace (Fin 0 → ℝ) X] [HasGroupoid X (plGroupoid 0)] :
    ∃ (ι : Type u) (U : ι → Set X), IsPLGoodOpenCover 0 U := by
  classical
  have hsing_open : ∀ x : X, IsOpen ({x} : Set X) := by
    intro x
    let e := chartAt (Fin 0 → ℝ) x
    have heq : ({x} : Set X) = e.source := by
      ext y
      simp only [Set.mem_singleton_iff]
      constructor
      · intro hy; rw [hy]; exact mem_chart_source _ x
      · intro hy
        exact e.injOn hy (mem_chart_source _ x) (Subsingleton.elim _ _)
    rw [heq]
    exact e.open_source
  refine ⟨X, fun x => {x}, hsing_open, ?_, ?_, ?_⟩
  · ext x; simp
  · intro x
    refine ⟨{x}, (hsing_open x).mem_nhds rfl, ?_⟩
    have hsub : {y : X | (({y} : Set X) ∩ {x}).Nonempty} ⊆ {x} := by
      rintro y ⟨z, hz1, hz2⟩
      exact (Set.mem_singleton_iff.mp hz1).symm.trans (Set.mem_singleton_iff.mp hz2)
    exact (Set.finite_singleton x).subset hsub
  · intro s hs
    obtain ⟨x, hx⟩ := hs
    by_cases hsing : s = {x}
    · right
      have hEq : (⋂ y ∈ s, ({y} : Set X)) = {x} := by rw [hsing]; simp
      let U : TopologicalSpace.Opens X := ⟨⋂ y ∈ s, {y}, isOpen_biInter_finset fun y _ => hsing_open y⟩
      have hxU : x ∈ (U : Set X) := by change x ∈ ⋂ y ∈ s, {y}; rw [hEq]; rfl
      have huniq : ∀ y : U, y = ⟨x, hxU⟩ := fun y => by
        apply Subtype.ext
        have hy : y.1 ∈ ⋂ z ∈ s, ({z} : Set X) := y.2
        rw [hEq] at hy
        exact Set.mem_singleton_iff.mp hy
      let homeo : U ≃ₜ (Fin 0 → ℝ) :=
        { toFun := fun _ => 0
          invFun := fun _ => ⟨x, hxU⟩
          left_inv := fun y => (huniq y).symm
          right_inv := fun _ => Subsingleton.elim _ _
          continuous_toFun := continuous_const
          continuous_invFun := continuous_const }
      refine ⟨{ toHomeomorph := homeo, mem_groupoid := fun c c' _ _ => ?_ }⟩
      let f := c.symm ≫ₕ homeo.toOpenPartialHomeomorph ≫ₕ c'
      change IsPLOn f f.source ∧ IsPLOn f.symm f.target
      exact ⟨isPLOn_congr (isPLOn_const (0 : Fin 0 → ℝ) f.open_source)
          (fun _ _ => Subsingleton.elim _ _),
        isPLOn_congr (isPLOn_const (0 : Fin 0 → ℝ) f.open_target)
          (fun _ _ => Subsingleton.elim _ _)⟩
    · left
      have hex : ∃ y ∈ s, y ≠ x := by
        by_contra hno; push Not at hno
        apply hsing; ext y; simp only [Finset.mem_singleton]
        exact ⟨fun hy => hno y hy, fun hy => hy ▸ hx⟩
      obtain ⟨y, hy, hyx⟩ := hex
      ext z
      simp only [Set.mem_iInter, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro h
      exact hyx ((h y hy).symm.trans (h x hx))

/-- Every `σ`-compact Hausdorff PL `n`-manifold admits a PL good open cover. -/
lemma exists_plGoodOpenCover_sigmaCompact {n : ℕ} {X : Type u} [TopologicalSpace X]
    [T2Space X] [SigmaCompactSpace X] [ChartedSpace (Fin n → ℝ) X]
    [HasGroupoid X (plGroupoid n)] :
    ∃ (ι : Type u) (U : ι → Set X), IsPLGoodOpenCover n U := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact exists_plGoodOpenCover_zero
  · obtain ⟨emb⟩ := exists_properPLEmbedding (n := n) (X := X)
    obtain ⟨gt⟩ := exists_globalTriangulation emb
    let ι : Type u := ULift.{u} {v : ℕ →₀ ℝ // {v} ∈ gt.K.faces}
    let U : ι → Set X := fun i => openStarVertex gt i.down.1
    refine ⟨ι, U, fun i => isOpen_openStarVertex gt i.down.1, ?_, ?_, ?_⟩
    · ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hx := Set.iUnion_eq_univ_iff.mp (iUnion_openStarVertex gt) x
      obtain ⟨v, hv⟩ := hx
      exact ⟨ULift.up v, hv⟩
    · intro x
      obtain ⟨W, hWnhds, hWfin⟩ := locallyFinite_openStarVertex gt x
      refine ⟨W, hWnhds, ?_⟩
      have hpre : {i : ι | (U i ∩ W).Nonempty} =
          ULift.down ⁻¹' {v : {v : ℕ →₀ ℝ // {v} ∈ gt.K.faces} | (openStarVertex gt v.1 ∩ W).Nonempty} := rfl
      rw [hpre]
      exact hWfin.preimage ULift.down_injective.injOn
    · intro s hs
      let s' : Finset (ℕ →₀ ℝ) := s.image (fun i => i.down.1)
      have hs'_ne : s'.Nonempty := hs.image _
      have hinter_eq : (⋂ i ∈ s, U i) = openStarSimplex gt s' := by
        rw [openStarSimplex_eq_biInter gt hs'_ne]
        ext x
        simp only [Set.mem_iInter, U, s', Finset.mem_image]
        exact ⟨fun h v ⟨i, hi, hv⟩ => hv ▸ h i hi,
          fun h i hi => h i.down.1 ⟨i, hi, rfl⟩⟩
      by_cases hs'_face : s' ∈ gt.K.faces
      · right
        have hopen_s' : IsOpen (openStarSimplex gt s') := by
          rw [← hinter_eq]
          exact isOpen_biInter_finset fun i _ => isOpen_openStarVertex gt i.down.1
        obtain ⟨φ⟩ := openStar_structomorph_rn hn gt hs'_face hopen_s'
        let O1 : TopologicalSpace.Opens X :=
          ⟨⋂ i ∈ s, U i, isOpen_biInter_finset fun i _ => isOpen_openStarVertex gt i.down.1⟩
        let O2 : TopologicalSpace.Opens X := ⟨openStarSimplex gt s', hopen_s'⟩
        have hOeq : O1 = O2 := TopologicalSpace.Opens.ext hinter_eq
        change Nonempty (Structomorph (plGroupoid n) O1 (Fin n → ℝ))
        rw [hOeq]
        exact ⟨φ⟩
      · left
        rw [hinter_eq]
        exact openStarSimplex_eq_empty_of_notMem gt hs'_ne hs'_face

/-- Part 1 of MathOverflow 185623: every Hausdorff paracompact PL `n`-manifold admits a PL good
open cover. -/
lemma exists_plGoodOpenCover {n : ℕ} {X : Type u} [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X] [ChartedSpace (Fin n → ℝ) X]
    [HasGroupoid X (plGroupoid n)] :
    ∃ (ι : Type u) (U : ι → Set X), IsPLGoodOpenCover n U := by
  classical
  have : LocallyConnectedSpace X := locallyConnectedSpace_of_chartedSpace_rn (n := n)
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (Fin n → ℝ) X
  let compOpen : ConnectedComponents X → TopologicalSpace.Opens X := fun α =>
    ⟨ConnectedComponents.mk ⁻¹' {α}, by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe α
      have hEq : ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x} = connectedComponent x := by
        ext y
        simp only [Set.mem_preimage, Set.mem_singleton_iff, ConnectedComponents.coe_eq_coe']
      rw [hEq]
      exact isOpen_connectedComponent⟩
  have hcomp_closed : ∀ α, IsClosed (compOpen α : Set X) := by
    intro α
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe α
    have hEq : (compOpen (ConnectedComponents.mk x) : Set X) = connectedComponent x := by
      ext y
      simp only [compOpen, TopologicalSpace.Opens.coe_mk, Set.mem_preimage, Set.mem_singleton_iff,
        ConnectedComponents.coe_eq_coe']
    rw [hEq]
    exact isClosed_connectedComponent
  have hcomp_exists : ∀ α : ConnectedComponents X,
      ∃ (ι : Type u) (U : ι → Set (compOpen α)), IsPLGoodOpenCover n U := by
    intro α
    obtain ⟨x0, rfl⟩ := ConnectedComponents.surjective_coe α
    have hEq : (compOpen (ConnectedComponents.mk x0) : Set X) = connectedComponent x0 := by
      ext y
      simp only [compOpen, TopologicalSpace.Opens.coe_mk, Set.mem_preimage, Set.mem_singleton_iff,
        ConnectedComponents.coe_eq_coe']
    have : ConnectedSpace (compOpen (ConnectedComponents.mk x0)) := by
      have hconn : IsConnected (compOpen (ConnectedComponents.mk x0) : Set X) := by
        rw [hEq]; exact isConnected_connectedComponent
      exact isConnected_iff_connectedSpace.mp hconn
    have : ParacompactSpace (compOpen (ConnectedComponents.mk x0)) :=
      (hcomp_closed _).isClosedEmbedding_subtypeVal.paracompactSpace
    have : LocallyCompactSpace (compOpen (ConnectedComponents.mk x0)) :=
      ChartedSpace.locallyCompactSpace (Fin n → ℝ) _
    have : SigmaCompactSpace (compOpen (ConnectedComponents.mk x0)) :=
      sigmaCompactSpace_of_connected_paracompact
    have : HasGroupoid (compOpen (ConnectedComponents.mk x0)) (plGroupoid n) :=
      TopologicalSpace.Opens.instHasGroupoid (plGroupoid n) (compOpen (ConnectedComponents.mk x0))
    exact exists_plGoodOpenCover_sigmaCompact (n := n)
  choose ιComp UComp hUComp using hcomp_exists
  choose hUopen hUrest using hUComp
  have hUcov : ∀ α, ⋃ i, UComp α i = Set.univ := fun α => (hUrest α).1
  have hUlf : ∀ α, LocallyFinite (UComp α) := fun α => (hUrest α).2.1
  have hUgood := fun α => (hUrest α).2.2
  let ιAll : Type u := Σ α : ConnectedComponents X, ιComp α
  let V : ιAll → Set X := fun p => Subtype.val '' UComp p.1 p.2
  have hVopen : ∀ p : ιAll, IsOpen (V p) := fun p =>
    (compOpen p.1).isOpen.isOpenMap_subtype_val _ (hUopen p.1 p.2)
  refine ⟨ιAll, V, hVopen, ?_, ?_, ?_⟩
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    let α := ConnectedComponents.mk x
    obtain ⟨i, hi⟩ := Set.iUnion_eq_univ_iff.mp (hUcov α) ⟨x, rfl⟩
    exact ⟨⟨α, i⟩, ⟨x, rfl⟩, hi, rfl⟩
  · intro x
    let α := ConnectedComponents.mk x
    obtain ⟨W0, hW0nhds, hW0fin⟩ := hUlf α ⟨x, rfl⟩
    obtain ⟨W1, hW1sub, hW1open, hxW1⟩ := mem_nhds_iff.mp hW0nhds
    let W : Set X := Subtype.val '' W1
    have hWopen : IsOpen W := (compOpen α).isOpen.isOpenMap_subtype_val _ hW1open
    have hxW : x ∈ W := ⟨⟨x, rfl⟩, hxW1, rfl⟩
    refine ⟨W, hWopen.mem_nhds hxW, ?_⟩
    have hsub : {p : ιAll | (V p ∩ W).Nonempty} ⊆
        (fun i => (⟨α, i⟩ : ιAll)) '' {i : ιComp α | (UComp α i ∩ W0).Nonempty} := by
      rintro ⟨β, i⟩ ⟨y, ⟨⟨z1, hz1U, rfl⟩, ⟨z2, hz2W1, hz12⟩⟩⟩
      have hβα : β = α := by
        have h1 : ConnectedComponents.mk z1.1 = β := z1.2
        have h2 : ConnectedComponents.mk z2.1 = α := z2.2
        rw [← h1, ← hz12, h2]
      subst hβα
      have hz_eq : z1 = z2 := Subtype.ext hz12.symm
      exact ⟨i, ⟨z2, hz_eq ▸ hz1U, hW1sub hz2W1⟩, rfl⟩
    exact (hW0fin.image _).subset hsub
  · intro s hs
    obtain ⟨⟨α, i0⟩, hi0s⟩ := hs
    by_cases hsame : ∀ p ∈ s, p.1 = α
    · let sα : Finset (ιComp α) :=
        s.attach.image fun (p : {q // q ∈ s}) => (hsame p.1 p.2) ▸ p.1.2
      have hsα_ne : sα.Nonempty := ⟨(hsame ⟨α, i0⟩ hi0s) ▸ i0,
        Finset.mem_image.mpr ⟨⟨⟨α, i0⟩, hi0s⟩, Finset.mem_attach _ _, rfl⟩⟩
      have hinter_eq : (⋂ p ∈ s, V p) = Subtype.val '' (⋂ i ∈ sα, UComp α i) := by
        ext x
        simp only [Set.mem_iInter, Set.mem_image, V]
        constructor
        · intro hx
          obtain ⟨z0, _, hz0x⟩ := hx ⟨α, i0⟩ hi0s
          refine ⟨z0, ?_, hz0x⟩
          intro i hi
          obtain ⟨⟨⟨β, j⟩, hβjs⟩, _, hij⟩ := Finset.mem_image.mp hi
          have hβα : β = α := hsame ⟨β, j⟩ hβjs
          obtain ⟨z, hzU, hzx⟩ := hx ⟨β, j⟩ hβjs
          subst hβα
          have hji : j = i := hij
          subst hji
          have hz_eq : z = z0 := Subtype.ext (hzx.trans hz0x.symm)
          exact hz_eq ▸ hzU
        · rintro ⟨z, hz, rfl⟩ ⟨β, j⟩ hβjs
          have hβα : β = α := hsame ⟨β, j⟩ hβjs
          subst hβα
          refine ⟨z, ?_, rfl⟩
          exact hz j (Finset.mem_image.mpr ⟨⟨⟨β, j⟩, hβjs⟩, Finset.mem_attach _ _, rfl⟩)
      rcases hUgood α sα hsα_ne with hemp | hφ
      · left
        rw [hinter_eq, hemp, Set.image_empty]
      · right
        obtain ⟨φ⟩ := hφ
        let O_sub : TopologicalSpace.Opens (compOpen α) :=
          ⟨⋂ i ∈ sα, UComp α i, isOpen_biInter_finset fun i _ => hUopen α i⟩
        let O_top : TopologicalSpace.Opens X :=
          ⟨⋂ p ∈ s, V p, isOpen_biInter_finset fun p _ => hVopen p⟩
        have htr : Structomorph (plGroupoid n) O_top O_sub :=
          structomorph_opens_subtype (compOpen α) O_sub O_top hinter_eq
        exact ⟨htr.trans φ⟩
    · left
      push Not at hsame
      obtain ⟨⟨β, j⟩, hβjs, hβα⟩ := hsame
      ext x
      simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
      intro hx
      obtain ⟨z1, _, hz1x⟩ := hx ⟨α, i0⟩ hi0s
      obtain ⟨z2, _, hz2x⟩ := hx ⟨β, j⟩ hβjs
      have h1 : ConnectedComponents.mk x = α := hz1x ▸ z1.2
      have h2 : ConnectedComponents.mk x = β := hz2x ▸ z2.2
      exact hβα (h2.symm.trans h1)

end OMA.P_mo_185623

theorem OMA.solution : type_of% @OMA.S_mo_185623.main := by
  refine ⟨?_, ?_⟩
  · intro n X _ _ _ _ _
    exact OMA.P_mo_185623.exists_plGoodOpenCover (n := n)
  · intro n X _ _ _ _ _ ι U hopen hcov
    exact OMA.P_mo_185623.exists_plPartitionOfUnity U hopen hcov
