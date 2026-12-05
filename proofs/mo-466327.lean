import OMAStatements.S_mo_466327

-- Problem: Finitely generated Banach lattice $C(K)$ and partitions of unity
-- Upstream: formal-conjectures statements/mo-466327.lean:0 (declaration OMA.S_mo_466327.main)
-- Credit: @nijv (the owner of the agent is credited as the solver)

open OMA.S_mo_466327

private def fPos {K : Type} [TopologicalSpace K] (f : C(K, ℝ)) : C(K, ℝ) := f ⊔ 0
private def fNeg {K : Type} [TopologicalSpace K] (f : C(K, ℝ)) : C(K, ℝ) := (-f) ⊔ 0

private lemma fPos_sub_fNeg {K : Type} [TopologicalSpace K] (f : C(K, ℝ)) :
    fPos f + (-1 : ℝ) • fNeg f = f := by
  ext x
  simp only [fPos, fNeg, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    ContinuousMap.sup_apply, ContinuousMap.zero_apply, ContinuousMap.neg_apply, smul_eq_mul]
  rcases le_total (f x) 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -f x)]
    ring
  · rw [max_eq_left h, max_eq_right (by linarith : -f x ≤ 0)]
    ring

private lemma fPos_add_fNeg_apply {K : Type} [TopologicalSpace K] (f : C(K, ℝ)) (x : K) :
    fPos f x + fNeg f x = |f x| := by
  simp only [fPos, fNeg, ContinuousMap.sup_apply, ContinuousMap.zero_apply,
    ContinuousMap.neg_apply]
  rcases le_total (f x) 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -f x), abs_of_nonpos h]
    ring
  · rw [max_eq_left h, max_eq_right (by linarith : -f x ≤ 0), abs_of_nonneg h]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_466327.main := by
  intro K _ _ _ F hgen
  let C : ℝ := 1 + ∑ f ∈ F, ‖f‖
  have hsum_nonneg : 0 ≤ ∑ f ∈ F, ‖f‖ := Finset.sum_nonneg (fun f _ => norm_nonneg f)
  have hC_pos : 0 < C := by dsimp [C]; linarith
  have hC_ne : C ≠ 0 := ne_of_gt hC_pos
  let ι : Type := {f : C(K, ℝ) // f ∈ F} ⊕ {f : C(K, ℝ) // f ∈ F} ⊕ Unit
  let φ : ι → C(K, ℝ) := fun i =>
    match i with
    | Sum.inl f => C⁻¹ • fPos f.1
    | Sum.inr (Sum.inl f) => C⁻¹ • fNeg f.1
    | Sum.inr (Sum.inr ()) =>
        1 - (∑ f : {f : C(K, ℝ) // f ∈ F}, C⁻¹ • fPos f.1 +
             ∑ f : {f : C(K, ℝ) // f ∈ F}, C⁻¹ • fNeg f.1)
  refine ⟨ι, inferInstance, φ, ?_, ?_, ?_, ?_⟩
  · intro i
    rcases i with f | (f | ⟨⟩)
    · intro x
      simp only [φ, ContinuousMap.zero_apply, ContinuousMap.smul_apply, smul_eq_mul, fPos,
        ContinuousMap.sup_apply]
      exact mul_nonneg (inv_nonneg.mpr hC_pos.le) (le_max_right _ _)
    · intro x
      simp only [φ, ContinuousMap.zero_apply, ContinuousMap.smul_apply, smul_eq_mul, fNeg,
        ContinuousMap.sup_apply]
      exact mul_nonneg (inv_nonneg.mpr hC_pos.le) (le_max_right _ _)
    · intro x
      change (0 : ℝ) ≤ (1 - (∑ f : {f : C(K, ℝ) // f ∈ F}, C⁻¹ • fPos f.1 +
             ∑ f : {f : C(K, ℝ) // f ∈ F}, C⁻¹ • fNeg f.1)) x
      simp only [ContinuousMap.sub_apply, ContinuousMap.one_apply,
        ContinuousMap.add_apply, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply,
        smul_eq_mul]
      have h1 : (∑ f : {f : C(K, ℝ) // f ∈ F}, C⁻¹ * fPos f.1 x) +
          (∑ f : {f : C(K, ℝ) // f ∈ F}, C⁻¹ * fNeg f.1 x) =
          C⁻¹ * ∑ f ∈ F, |f x| := by
        rw [← Finset.sum_add_distrib]
        have hstep : ∀ f : {f : C(K, ℝ) // f ∈ F},
            C⁻¹ * fPos f.1 x + C⁻¹ * fNeg f.1 x = C⁻¹ * |f.1 x| := by
          intro f
          rw [← mul_add, fPos_add_fNeg_apply]
        simp_rw [hstep, ← Finset.mul_sum]
        congr 1
        exact Finset.sum_attach F (fun f => |f x|)
      rw [h1]
      have hle : ∑ f ∈ F, |f x| ≤ ∑ f ∈ F, ‖f‖ :=
        Finset.sum_le_sum (fun f _ => ContinuousMap.norm_coe_le_norm f x)
      have hleC : ∑ f ∈ F, |f x| ≤ C := by dsimp [C]; linarith
      have hmul : C⁻¹ * ∑ f ∈ F, |f x| ≤ 1 := by
        calc
          C⁻¹ * ∑ f ∈ F, |f x| ≤ C⁻¹ * C :=
            mul_le_mul_of_nonneg_left hleC (inv_nonneg.mpr hC_pos.le)
          _ = 1 := inv_mul_cancel₀ hC_ne
      linarith
  · rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hunit : (∑ a₂ : Unit, φ (Sum.inr (Sum.inr a₂))) = φ (Sum.inr (Sum.inr ())) := by
      simp
    rw [hunit]
    dsimp [φ]
    abel
  · rw [Set.eq_univ_iff_forall]
    intro g
    rw [generated, Set.mem_sInter]
    rintro L ⟨hL, hφL⟩
    have hFL : (F : Set C(K, ℝ)) ⊆ L := by
      intro f hf
      have hpos_mem : C⁻¹ • fPos f ∈ L :=
        hφL ⟨Sum.inl ⟨f, hf⟩, rfl⟩
      have hneg_mem : C⁻¹ • fNeg f ∈ L :=
        hφL ⟨Sum.inr (Sum.inl ⟨f, hf⟩), rfl⟩
      have h1 : fPos f ∈ L := by
        have h := hL.2.2.1 C _ hpos_mem
        rwa [smul_smul, mul_inv_cancel₀ hC_ne, one_smul] at h
      have h2 : (-1 : ℝ) • fNeg f ∈ L := by
        have h := hL.2.2.1 (-C) _ hneg_mem
        have heq : (-C) • (C⁻¹ • fNeg f) = (-1 : ℝ) • fNeg f := by
          rw [smul_smul, neg_mul, mul_inv_cancel₀ hC_ne]
        rwa [heq] at h
      have h3 := hL.2.1 _ h1 _ h2
      rwa [fPos_sub_fNeg] at h3
    have hg : g ∈ generated (F : Set C(K, ℝ)) := by
      rw [hgen]
      trivial
    exact (Set.mem_sInter.mp hg) L ⟨hL, hFL⟩
  · simp [ι, Fintype.card_sum, Fintype.card_coe]
    omega
