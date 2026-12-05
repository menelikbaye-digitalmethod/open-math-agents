import OMAStatements.S_mo_370461

/-!
# Proof for mo-370461

Proves surjectivity of a `C¹` map `f : closure Ω₁ → closure Ω₂` obtained as a strong `W^{1,2}`
limit of `C¹` orientation-preserving bijections `f_n : closure Ω₁ → closure Ω₂`.
-/

namespace OMA.P_mo_370461

section

open MeasureTheory Set Filter
open scoped Topology NNReal

abbrev E2 := EuclideanSpace ℝ (Fin 2)

lemma continuousLinearMap_bijective_of_det_ne_zero (L : E2 →L[ℝ] E2) (hdet : L.det ≠ 0) :
    Function.Bijective L := by
  have hker : LinearMap.ker L.toLinearMap = ⊥ := by
    by_contra hne
    exact hdet ((LinearMap.det_eq_zero_iff_ker_ne_bot (f := L.toLinearMap)).mpr hne)
  have hinj : Function.Injective L.toLinearMap := LinearMap.ker_eq_bot.mp hker
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

noncomputable def continuousLinearEquivOfDetNeZero (L : E2 →L[ℝ] E2) (hdet : L.det ≠ 0) :
    E2 ≃L[ℝ] E2 :=
  (LinearEquiv.ofBijective L.toLinearMap
    (continuousLinearMap_bijective_of_det_ne_zero L hdet)).toContinuousLinearEquiv

@[simp]
lemma continuousLinearEquivOfDetNeZero_toCLM (L : E2 →L[ℝ] E2) (hdet : L.det ≠ 0) :
    (continuousLinearEquivOfDetNeZero L hdet : E2 →L[ℝ] E2) = L := by
  ext x
  rfl

lemma frontier_eq_zero_of_c1 (Ω : Set E2) (hbd : Bornology.IsBounded Ω)
    (hc1 : OMA.S_mo_370461.HasC1Boundary Ω) : volume (frontier Ω) = 0 := by
  have h_loc : ∀ x ∈ frontier Ω, ∃ V : Set E2, IsOpen V ∧ x ∈ V ∧
      volume (V ∩ frontier Ω) = 0 := by
    intro x hx
    obtain ⟨U, hU_open, hxU, ρ, hρ_cd, hρ'_ne, hU_eq⟩ := hc1 x hx
    have hρ_zero : ∀ y ∈ U ∩ frontier Ω, ρ y = 0 := by
      intro y ⟨hyU, hyF⟩
      have h_cont : ContinuousAt ρ y := hρ_cd.continuousOn.continuousAt (hU_open.mem_nhds hyU)
      have h_le : ρ y ≤ 0 := by
        have hy_cl : y ∈ closure (U ∩ Ω) := by
          rw [mem_closure_iff_nhds]
          intro t ht
          obtain ⟨z, hz1, hz2⟩ :=
            mem_closure_iff_nhds.mp hyF.1 (t ∩ U) (Filter.inter_mem ht (hU_open.mem_nhds hyU))
          exact ⟨z, hz1.1, hz1.2, hz2⟩
        obtain ⟨z, hz_mem, hz_tend⟩ := mem_closure_iff_seq_limit.mp hy_cl
        refine le_of_tendsto (h_cont.tendsto.comp hz_tend) (Eventually.of_forall fun k => ?_)
        have hzk : z k ∈ {w ∈ U | ρ w < 0} := hU_eq ▸ hz_mem k
        exact hzk.2.le
      have h_ge : 0 ≤ ρ y := by
        have hy_compl : y ∈ closure (Ωᶜ) := by rw [closure_compl]; exact hyF.2
        have hy_cl : y ∈ closure (U ∩ Ωᶜ) := by
          rw [mem_closure_iff_nhds]
          intro t ht
          obtain ⟨z, hz1, hz2⟩ :=
            mem_closure_iff_nhds.mp hy_compl (t ∩ U) (Filter.inter_mem ht (hU_open.mem_nhds hyU))
          exact ⟨z, hz1.1, hz1.2, hz2⟩
        obtain ⟨z, hz_mem, hz_tend⟩ := mem_closure_iff_seq_limit.mp hy_cl
        refine ge_of_tendsto (h_cont.tendsto.comp hz_tend) (Eventually.of_forall fun k => ?_)
        by_contra! hlt
        have hzk : z k ∈ U ∩ Ω := hU_eq.symm ▸ ⟨(hz_mem k).1, hlt⟩
        exact (hz_mem k).2 hzk.2
      exact le_antisymm h_le h_ge
    set L₁ : E2 →L[ℝ] ℝ := fderiv ℝ ρ x
    obtain ⟨v, hv⟩ : ∃ v : E2, L₁ v ≠ 0 := by
      by_contra h_all
      push Not at h_all
      exact hρ'_ne (ContinuousLinearMap.ext h_all)
    have h_range_top : LinearMap.range L₁.toLinearMap = ⊤ := by
      rw [eq_top_iff]
      intro r _
      refine ⟨(r / L₁ v) • v, ?_⟩
      change L₁ ((r / L₁ v) • v) = r
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
    have h_ker_finrank : Module.finrank ℝ (LinearMap.ker L₁.toLinearMap) = 1 := by
      have h_rk := LinearMap.finrank_range_add_finrank_ker L₁.toLinearMap
      rw [h_range_top, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at h_rk
      omega
    have h_ker_ne : LinearMap.ker L₁.toLinearMap ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at h_ker_finrank
      omega
    obtain ⟨w, hw_ker, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h_ker_ne
    let e₀ : E2 := EuclideanSpace.single 0 (1 : ℝ)
    let e₁ : E2 := EuclideanSpace.single 1 (1 : ℝ)
    have he₀₀ : e₀ 0 = 1 := by simp [e₀]
    have he₀₁ : e₀ 1 = 0 := by simp [e₀]
    have he₁₀ : e₁ 0 = 0 := by simp [e₁]
    have he₁₁ : e₁ 1 = 1 := by simp [e₁]
    let Ψ : E2 → E2 := fun y => (ρ y) • e₀ + (inner ℝ w y) • e₁
    let T : E2 →L[ℝ] E2 := (L₁.smulRight e₀) + ((innerSL ℝ w).smulRight e₁)
    have hT_inj : Function.Injective T := by
      change Function.Injective T.toLinearMap
      rw [← LinearMap.ker_eq_bot]
      rw [Submodule.eq_bot_iff]
      intro u hu
      have hTu : T u = 0 := hu
      have h0 : L₁ u = 0 := by
        have h := congr_arg (fun z : E2 => z 0) hTu
        simpa [T, he₀₀, he₁₀] using h
      have h1 : inner ℝ w u = 0 := by
        have h := congr_arg (fun z : E2 => z 1) hTu
        simpa [T, he₀₁, he₁₁] using h
      have hu_ker : u ∈ LinearMap.ker L₁.toLinearMap := h0
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' ⟨w, hw_ker⟩ (by simpa)).mp h_ker_finrank
        ⟨u, hu_ker⟩
      have hcu : c • w = u := congr_arg Subtype.val hc
      rw [← hcu, real_inner_smul_right] at h1
      have hww : inner ℝ w w ≠ 0 := fun h => hw_ne (inner_self_eq_zero.mp h)
      rcases mul_eq_zero.mp h1 with hc0 | hww0
      · rw [← hcu, hc0, zero_smul]
      · exact absurd hww0 hww
    have hT_det : T.det ≠ 0 := by
      intro hdet0
      have hne : LinearMap.ker T.toLinearMap ≠ ⊥ :=
        (LinearMap.det_eq_zero_iff_ker_ne_bot (f := T.toLinearMap)).mp hdet0
      exact hne (LinearMap.ker_eq_bot.mpr hT_inj)
    have hΨ_cd : ContDiffOn ℝ 1 Ψ U := by
      have h_lin : ContDiffOn ℝ 1 (fun y : E2 => (inner ℝ w y) • e₁) U :=
        ((innerSL ℝ w).contDiff.smul contDiff_const).contDiffOn
      exact (hρ_cd.smul contDiffOn_const).add h_lin
    have hΨ_at : ContDiffAt ℝ 1 Ψ x := hΨ_cd.contDiffAt (hU_open.mem_nhds hxU)
    have hρ_at : HasFDerivAt ρ L₁ x :=
      ((hρ_cd.contDiffAt (hU_open.mem_nhds hxU)).differentiableAt one_ne_zero).hasFDerivAt
    have hΨ_at' : HasFDerivAt Ψ T x :=
      (hρ_at.smul_const e₀).add (((innerSL ℝ w).hasFDerivAt).smul_const e₁)
    let Teq : E2 ≃L[ℝ] E2 := continuousLinearEquivOfDetNeZero T hT_det
    have hΨ_eq : HasFDerivAt Ψ (Teq : E2 →L[ℝ] E2) x := by
      simpa [Teq] using hΨ_at'
    let P : OpenPartialHomeomorph E2 E2 := hΨ_at.toOpenPartialHomeomorph Ψ hΨ_eq one_ne_zero
    have h_cont_fderiv : ContinuousOn (fderiv ℝ Ψ) U :=
      hΨ_cd.continuousOn_fderiv_of_isOpen hU_open le_rfl
    have h_fderiv_x : fderiv ℝ Ψ x = T := hΨ_at'.fderiv
    have h_det_open : IsOpen {y ∈ U | (fderiv ℝ Ψ y).det ≠ 0} := by
      have h_cont_det : ContinuousOn (fun y => (fderiv ℝ Ψ y).det) U :=
        ContinuousLinearMap.continuous_det.comp_continuousOn h_cont_fderiv
      exact h_cont_det.isOpen_inter_preimage hU_open isOpen_ne
    have hx_det : x ∈ {y ∈ U | (fderiv ℝ Ψ y).det ≠ 0} := ⟨hxU, by rwa [h_fderiv_x]⟩
    let V : Set E2 := {y ∈ U | (fderiv ℝ Ψ y).det ≠ 0} ∩ P.source
    have hV_open : IsOpen V := h_det_open.inter P.open_source
    have hxV : x ∈ V := ⟨hx_det, hΨ_at.mem_toOpenPartialHomeomorph_source hΨ_eq one_ne_zero⟩
    have hV_sub_U : V ⊆ U := fun y hy => hy.1.1
    have hV_sub_src : V ⊆ P.source := fun y hy => hy.2
    have h_diff_symm : DifferentiableOn ℝ P.symm (P '' V) := by
      intro z hz
      obtain ⟨y, hyV, rfl⟩ := hz
      have hyU : y ∈ U := hV_sub_U hyV
      have hy_src : y ∈ P.source := hV_sub_src hyV
      have hy_det : (fderiv ℝ Ψ y).det ≠ 0 := hyV.1.2
      have hρ_y : HasFDerivAt ρ (fderiv ℝ ρ y) y :=
        ((hρ_cd.contDiffAt (hU_open.mem_nhds hyU)).differentiableAt one_ne_zero).hasFDerivAt
      have hΨ_y : HasFDerivAt Ψ ((fderiv ℝ ρ y).smulRight e₀ + (innerSL ℝ w).smulRight e₁) y :=
        (hρ_y.smul_const e₀).add (((innerSL ℝ w).hasFDerivAt).smul_const e₁)
      have hΨ_y' : HasFDerivAt Ψ (fderiv ℝ Ψ y) y := by
        rwa [← hΨ_y.fderiv] at hΨ_y
      let Leq : E2 ≃L[ℝ] E2 := continuousLinearEquivOfDetNeZero (fderiv ℝ Ψ y) hy_det
      have hΨ_y'' : HasFDerivAt Ψ (Leq : E2 →L[ℝ] E2) y := by
        simpa [Leq] using hΨ_y'
      have hP_y : HasFDerivAt P (Leq : E2 →L[ℝ] E2) (P.symm (P y)) := by
        rw [P.left_inv hy_src]
        exact hΨ_y''.congr_of_eventuallyEq EventuallyEq.rfl
      have hz_tgt : P y ∈ P.target := P.map_source hy_src
      exact ((P.hasFDerivAt_symm hz_tgt hP_y).differentiableAt).differentiableWithinAt
    let S : Set E2 := (Submodule.span ℝ {e₁} : Set E2)
    have hS_ne_top : Submodule.span ℝ {e₁} ≠ ⊤ := by
      intro htop
      have hmem : e₀ ∈ Submodule.span ℝ {e₁} := htop ▸ Submodule.mem_top
      rw [Submodule.mem_span_singleton] at hmem
      obtain ⟨c, hc⟩ := hmem
      have h0 := congr_arg (fun z : E2 => z 0) hc
      simp [he₁₀, he₀₀] at h0
    have hS_zero : volume S = 0 := Measure.addHaar_submodule volume _ hS_ne_top
    have h_img_zero : volume (P.symm '' ((P '' V) ∩ S)) = 0 := by
      refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        (h_diff_symm.mono inter_subset_left) ?_
      exact measure_mono_null inter_subset_right hS_zero
    have h_sub_img : V ∩ frontier Ω ⊆ P.symm '' ((P '' V) ∩ S) := by
      intro y ⟨hyV, hyF⟩
      have hyU : y ∈ U := hV_sub_U hyV
      have hy_src : y ∈ P.source := hV_sub_src hyV
      have hρy : ρ y = 0 := hρ_zero y ⟨hyU, hyF⟩
      have hPy_eq : P y = Ψ y := rfl
      have hPy_mem_S : P y ∈ S := by
        rw [hPy_eq]
        dsimp only [Ψ]
        rw [hρy, zero_smul, zero_add]
        exact Submodule.mem_span_singleton.mpr ⟨inner ℝ w y, rfl⟩
      refine ⟨P y, ⟨⟨y, hyV, rfl⟩, hPy_mem_S⟩, P.left_inv hy_src⟩
    exact ⟨V, hV_open, hxV, measure_mono_null h_sub_img h_img_zero⟩
  have h_cpt : IsCompact (frontier Ω) :=
    hbd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  choose V hV_open hxV hV_zero using fun x : frontier Ω => h_loc x.1 x.2
  have h_cover : frontier Ω ⊆ ⋃ x : frontier Ω, V x := fun y hy =>
    Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxV ⟨y, hy⟩⟩
  obtain ⟨t, ht⟩ := h_cpt.elim_finite_subcover V hV_open h_cover
  have h_sub_union : frontier Ω ⊆ ⋃ x ∈ (t : Set (frontier Ω)), V x ∩ frontier Ω := by
    intro y hy
    obtain ⟨x, hxt, hyVx⟩ := Set.mem_iUnion₂.mp (ht hy)
    exact Set.mem_iUnion₂.mpr ⟨x, hxt, hyVx, hy⟩
  refine measure_mono_null h_sub_union ?_
  rw [measure_biUnion_null_iff t.countable_toSet]
  intro x _
  exact hV_zero x

lemma det_sub_bound (A B : E2 →L[ℝ] E2) :
    |A.det - B.det| ≤ 2 * ‖A - B‖ ^ 2 + 4 * ‖B‖ * ‖A - B‖ := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have h_det : ∀ L : E2 →L[ℝ] E2,
      L.det = inner ℝ (b 0) (L (b 0)) * inner ℝ (b 1) (L (b 1)) -
        inner ℝ (b 0) (L (b 1)) * inner ℝ (b 1) (L (b 0)) := by
    intro L
    change (L.toLinearMap).det = _
    rw [← LinearMap.det_toMatrix b.toBasis, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis,
      ContinuousLinearMap.coe_coe]
  have h_entry : ∀ (L : E2 →L[ℝ] E2) (i j : Fin 2), |inner ℝ (b i) (L (b j))| ≤ ‖L‖ := by
    intro L i j
    calc
      |inner ℝ (b i) (L (b j))| ≤ ‖b i‖ * ‖L (b j)‖ := abs_real_inner_le_norm _ _
      _ = 1 * ‖L (b j)‖ := by rw [b.orthonormal.norm_eq_one]
      _ = ‖L (b j)‖ := one_mul _
      _ ≤ ‖L‖ * ‖b j‖ := L.le_opNorm _
      _ = ‖L‖ := by rw [b.orthonormal.norm_eq_one, mul_one]
  set d00 := inner ℝ (b 0) (A (b 0)) - inner ℝ (b 0) (B (b 0))
  set d11 := inner ℝ (b 1) (A (b 1)) - inner ℝ (b 1) (B (b 1))
  set d01 := inner ℝ (b 0) (A (b 1)) - inner ℝ (b 0) (B (b 1))
  set d10 := inner ℝ (b 1) (A (b 0)) - inner ℝ (b 1) (B (b 0))
  have hd_entry : ∀ i j : Fin 2, |inner ℝ (b i) (A (b j)) - inner ℝ (b i) (B (b j))| ≤ ‖A - B‖ := by
    intro i j
    have h_eq : inner ℝ (b i) (A (b j)) - inner ℝ (b i) (B (b j)) =
        inner ℝ (b i) ((A - B) (b j)) := by
      rw [sub_apply, inner_sub_right]
    rw [h_eq]
    exact h_entry (A - B) i j
  have hd00 : |d00| ≤ ‖A - B‖ := hd_entry 0 0
  have hd11 : |d11| ≤ ‖A - B‖ := hd_entry 1 1
  have hd01 : |d01| ≤ ‖A - B‖ := hd_entry 0 1
  have hd10 : |d10| ≤ ‖A - B‖ := hd_entry 1 0
  have hb00 : |inner ℝ (b 0) (B (b 0))| ≤ ‖B‖ := h_entry B 0 0
  have hb11 : |inner ℝ (b 1) (B (b 1))| ≤ ‖B‖ := h_entry B 1 1
  have hb01 : |inner ℝ (b 0) (B (b 1))| ≤ ‖B‖ := h_entry B 0 1
  have hb10 : |inner ℝ (b 1) (B (b 0))| ≤ ‖B‖ := h_entry B 1 0
  rw [h_det A, h_det B]
  have h_id :
      inner ℝ (b 0) (A (b 0)) * inner ℝ (b 1) (A (b 1)) -
          inner ℝ (b 0) (A (b 1)) * inner ℝ (b 1) (A (b 0)) -
        (inner ℝ (b 0) (B (b 0)) * inner ℝ (b 1) (B (b 1)) -
          inner ℝ (b 0) (B (b 1)) * inner ℝ (b 1) (B (b 0))) =
      d00 * d11 + d00 * inner ℝ (b 1) (B (b 1)) + inner ℝ (b 0) (B (b 0)) * d11 -
        (d01 * d10 + d01 * inner ℝ (b 1) (B (b 0)) + inner ℝ (b 0) (B (b 1)) * d10) := by
    simp only [d00, d11, d01, d10]
    ring
  rw [h_id]
  calc
    |d00 * d11 + d00 * inner ℝ (b 1) (B (b 1)) + inner ℝ (b 0) (B (b 0)) * d11 -
        (d01 * d10 + d01 * inner ℝ (b 1) (B (b 0)) + inner ℝ (b 0) (B (b 1)) * d10)|
      ≤ |d00 * d11| + |d00 * inner ℝ (b 1) (B (b 1))| + |inner ℝ (b 0) (B (b 0)) * d11| +
          (|d01 * d10| + |d01 * inner ℝ (b 1) (B (b 0))| + |inner ℝ (b 0) (B (b 1)) * d10|) := by
        calc
          _ ≤ |d00 * d11 + d00 * inner ℝ (b 1) (B (b 1)) + inner ℝ (b 0) (B (b 0)) * d11| +
                |d01 * d10 + d01 * inner ℝ (b 1) (B (b 0)) +
                  inner ℝ (b 0) (B (b 1)) * d10| := abs_sub _ _
          _ ≤ (|d00 * d11 + d00 * inner ℝ (b 1) (B (b 1))| +
                  |inner ℝ (b 0) (B (b 0)) * d11|) +
                (|d01 * d10 + d01 * inner ℝ (b 1) (B (b 0))| +
                  |inner ℝ (b 0) (B (b 1)) * d10|) := by
              gcongr <;> exact abs_add_le _ _
          _ ≤ (|d00 * d11| + |d00 * inner ℝ (b 1) (B (b 1))| +
                  |inner ℝ (b 0) (B (b 0)) * d11|) +
                (|d01 * d10| + |d01 * inner ℝ (b 1) (B (b 0))| +
                  |inner ℝ (b 0) (B (b 1)) * d10|) := by
              gcongr <;> exact abs_add_le _ _
    _ = |d00| * |d11| + |d00| * |inner ℝ (b 1) (B (b 1))| + |inner ℝ (b 0) (B (b 0))| * |d11| +
          (|d01| * |d10| + |d01| * |inner ℝ (b 1) (B (b 0))| +
            |inner ℝ (b 0) (B (b 1))| * |d10|) := by
        simp only [abs_mul]
    _ ≤ ‖A - B‖ * ‖A - B‖ + ‖A - B‖ * ‖B‖ + ‖B‖ * ‖A - B‖ +
          (‖A - B‖ * ‖A - B‖ + ‖A - B‖ * ‖B‖ + ‖B‖ * ‖A - B‖) := by
        gcongr
    _ = 2 * ‖A - B‖ ^ 2 + 4 * ‖B‖ * ‖A - B‖ := by ring

lemma continuousOn_bound_of_compact {s : Set E2} (hs : IsCompact s) {g : E2 → ℝ}
    (hg : ContinuousOn g s) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ s, |g x| ≤ C := by
  by_cases hne : s.Nonempty
  · obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn hg
    refine ⟨max C 0, le_max_right _ _, fun x hx => (le_trans ?_ (le_max_left _ _))⟩
    simpa [Real.norm_eq_abs] using hC x hx
  · rw [not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨0, le_rfl, fun _ hx => False.elim hx⟩

lemma integrableOn_of_continuousOn_bounded {Ω : Set E2} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bd : Bornology.IsBounded Ω) {g : E2 → ℝ} (hg : ContinuousOn g (closure Ω)) :
    IntegrableOn g Ω volume := by
  obtain ⟨C, _, hC⟩ := continuousOn_bound_of_compact hΩ_bd.isCompact_closure hg
  have hfin : volume Ω < ⊤ := hΩ_bd.measure_lt_top
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa [Measure.restrict_apply] using hfin⟩
  exact Integrable.of_bound ((hg.mono subset_closure).aestronglyMeasurable hΩ_meas) C
    (ae_restrict_of_forall_mem hΩ_meas fun x hx => by
      simpa [Real.norm_eq_abs] using hC x (subset_closure hx))

lemma integral_abs_le_l2 {Ω : Set E2} (hΩ_meas : MeasurableSet Ω) (hΩ_bd : Bornology.IsBounded Ω)
    {g : E2 → ℝ} (hg_cont : ContinuousOn g (closure Ω)) :
    ∫ x in Ω, |g x| ≤ Real.sqrt (volume.real Ω) * Real.sqrt (∫ x in Ω, g x ^ 2) := by
  have hfin : volume Ω < ⊤ := hΩ_bd.measure_lt_top
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa [Measure.restrict_apply] using hfin⟩
  obtain ⟨C, _, hC⟩ := continuousOn_bound_of_compact hΩ_bd.isCompact_closure hg_cont
  have hg_aem : AEStronglyMeasurable (fun x => |g x|) (volume.restrict Ω) :=
    ((hg_cont.abs.mono subset_closure).aestronglyMeasurable hΩ_meas)
  have hg_mem : MemLp (fun x => |g x|) (ENNReal.ofReal 2) (volume.restrict Ω) :=
    MemLp.of_bound hg_aem C (ae_restrict_of_forall_mem hΩ_meas fun x hx => by
      simpa [Real.norm_eq_abs] using hC x (subset_closure hx))
  have h1_mem : MemLp (fun _ : E2 => (1 : ℝ)) (ENNReal.ofReal 2) (volume.restrict Ω) :=
    memLp_const 1
  have hpq : (2 : ℝ).HolderConjugate 2 := ⟨by norm_num, by norm_num, by norm_num⟩
  have h_hol := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (ae_of_all _ fun _ => zero_le_one) (ae_of_all _ fun _ => abs_nonneg _) h1_mem hg_mem
  have h_lhs : ∫ x in Ω, (1 : ℝ) * |g x| = ∫ x in Ω, |g x| := by
    simp_rw [one_mul]
  have h_int1 : (∫ x in Ω, (1 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = Real.sqrt (volume.real Ω) := by
    rw [← Real.sqrt_eq_rpow]
    congr 1
    simp [Measure.real_def]
  have h_int2 : (∫ x in Ω, |g x| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = Real.sqrt (∫ x in Ω, g x ^ 2) := by
    rw [← Real.sqrt_eq_rpow]
    congr 2
    ext x
    rw [Real.rpow_two, sq_abs]
  rw [h_lhs, h_int1, h_int2] at h_hol
  exact h_hol

lemma bound_int_step {Ω₁ : Set E2} (hΩ₁_open : IsOpen Ω₁) (hΩ₁_bd : Bornology.IsBounded Ω₁)
    {fn f : E2 → E2} {φ : E2 → ℝ}
    (hfn_cd : ∀ x ∈ closure Ω₁, ContDiffAt ℝ 1 fn x)
    (hf_cd : ∀ x ∈ closure Ω₁, ContDiffAt ℝ 1 f x)
    (hφ_cont : Continuous φ)
    (hφ_f_zero : ∀ x ∈ closure Ω₁, φ (f x) = 0)
    {M Cf Cdet : ℝ} (hM_nn : 0 ≤ M) (hM_bd : ∀ y, |φ y| ≤ M)
    (hCf_nn : 0 ≤ Cf) (hCf_bd : ∀ x ∈ closure Ω₁, ‖fderiv ℝ f x‖ ≤ Cf)
    (hCdet_nn : 0 ≤ Cdet) (hCdet_bd : ∀ x ∈ closure Ω₁, |(fderiv ℝ f x).det| ≤ Cdet)
    {K : ℝ≥0} (hK_lip : LipschitzWith K φ) :
    ∫ x in Ω₁, |(fderiv ℝ fn x).det| * φ (fn x) ≤
      M * (2 * (∫ x in Ω₁, ‖fderiv ℝ fn x - fderiv ℝ f x‖ ^ 2) +
        4 * Cf * (Real.sqrt (volume.real Ω₁) *
          Real.sqrt (∫ x in Ω₁, ‖fderiv ℝ fn x - fderiv ℝ f x‖ ^ 2))) +
      Cdet * (K : ℝ) * (Real.sqrt (volume.real Ω₁) *
        Real.sqrt (∫ x in Ω₁, ‖fn x - f x‖ ^ 2)) := by
  have hf_cont : ContinuousOn f (closure Ω₁) := fun x hx => (hf_cd x hx).continuousAt.continuousWithinAt
  have h_df_cont : ContinuousOn (fderiv ℝ f) (closure Ω₁) := fun x hx =>
    ((hf_cd x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have h_fn_cont : ContinuousOn fn (closure Ω₁) := fun x hx =>
    (hfn_cd x hx).continuousAt.continuousWithinAt
  have h_dfn_cont : ContinuousOn (fderiv ℝ fn) (closure Ω₁) := fun x hx =>
    ((hfn_cd x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have h_diff_f : ContinuousOn (fun x => ‖fn x - f x‖) (closure Ω₁) := (h_fn_cont.sub hf_cont).norm
  have h_diff_df : ContinuousOn (fun x => ‖fderiv ℝ fn x - fderiv ℝ f x‖) (closure Ω₁) :=
    (h_dfn_cont.sub h_df_cont).norm
  have h_int_lhs : IntegrableOn (fun x => |(fderiv ℝ fn x).det| * φ (fn x)) Ω₁ volume := by
    refine integrableOn_of_continuousOn_bounded hΩ₁_open.measurableSet hΩ₁_bd ?_
    exact (ContinuousLinearMap.continuous_det.comp_continuousOn h_dfn_cont).abs.mul
      (hφ_cont.comp_continuousOn h_fn_cont)
  have h_int_d2 : IntegrableOn (fun x => ‖fderiv ℝ fn x - fderiv ℝ f x‖ ^ 2) Ω₁ volume :=
    integrableOn_of_continuousOn_bounded hΩ₁_open.measurableSet hΩ₁_bd (h_diff_df.pow 2)
  have h_int_d1 : IntegrableOn (fun x => ‖fderiv ℝ fn x - fderiv ℝ f x‖) Ω₁ volume :=
    integrableOn_of_continuousOn_bounded hΩ₁_open.measurableSet hΩ₁_bd h_diff_df
  have h_int_f1 : IntegrableOn (fun x => ‖fn x - f x‖) Ω₁ volume :=
    integrableOn_of_continuousOn_bounded hΩ₁_open.measurableSet hΩ₁_bd h_diff_f
  have h_int_rhs : IntegrableOn (fun x =>
      M * (2 * ‖fderiv ℝ fn x - fderiv ℝ f x‖ ^ 2 +
        4 * Cf * ‖fderiv ℝ fn x - fderiv ℝ f x‖) +
      Cdet * (K : ℝ) * ‖fn x - f x‖) Ω₁ volume :=
    (((h_int_d2.const_mul 2).add (h_int_d1.const_mul (4 * Cf))).const_mul M).add
      (h_int_f1.const_mul (Cdet * (K : ℝ)))
  have h_pt : ∀ x ∈ Ω₁, |(fderiv ℝ fn x).det| * φ (fn x) ≤
      M * (2 * ‖fderiv ℝ fn x - fderiv ℝ f x‖ ^ 2 +
        4 * Cf * ‖fderiv ℝ fn x - fderiv ℝ f x‖) +
      Cdet * (K : ℝ) * ‖fn x - f x‖ := by
    intro x hx
    have hx_cl : x ∈ closure Ω₁ := subset_closure hx
    have h_det_diff : |(|(fderiv ℝ fn x).det| - |(fderiv ℝ f x).det|)| ≤
        2 * ‖fderiv ℝ fn x - fderiv ℝ f x‖ ^ 2 +
          4 * Cf * ‖fderiv ℝ fn x - fderiv ℝ f x‖ := by
      calc
        |(|(fderiv ℝ fn x).det| - |(fderiv ℝ f x).det|)|
          ≤ |(fderiv ℝ fn x).det - (fderiv ℝ f x).det| := abs_abs_sub_abs_le_abs_sub _ _
        _ ≤ 2 * ‖fderiv ℝ fn x - fderiv ℝ f x‖ ^ 2 +
            4 * ‖fderiv ℝ f x‖ * ‖fderiv ℝ fn x - fderiv ℝ f x‖ := det_sub_bound _ _
        _ ≤ 2 * ‖fderiv ℝ fn x - fderiv ℝ f x‖ ^ 2 +
            4 * Cf * ‖fderiv ℝ fn x - fderiv ℝ f x‖ := by
            gcongr
            exact hCf_bd x hx_cl
    have h_lip : |φ (fn x) - φ (f x)| ≤ (K : ℝ) * ‖fn x - f x‖ := by
      simpa [Real.dist_eq, dist_eq_norm] using hK_lip.dist_le_mul (fn x) (f x)
    have hφ_fx : φ (f x) = 0 := hφ_f_zero x hx_cl
    have h_tri : |(fderiv ℝ fn x).det| * φ (fn x) ≤
        |(|(fderiv ℝ fn x).det| - |(fderiv ℝ f x).det|)| * |φ (fn x)| +
          |(fderiv ℝ f x).det| * |φ (fn x) - φ (f x)| := by
      calc
        |(fderiv ℝ fn x).det| * φ (fn x)
          = (|(fderiv ℝ fn x).det| - |(fderiv ℝ f x).det|) * φ (fn x) +
              |(fderiv ℝ f x).det| * (φ (fn x) - φ (f x)) := by
            rw [hφ_fx, sub_zero]; ring
        _ ≤ |(|(fderiv ℝ fn x).det| - |(fderiv ℝ f x).det|) * φ (fn x)| +
              |(|(fderiv ℝ f x).det| * (φ (fn x) - φ (f x)))| :=
            add_le_add (le_abs_self _) (le_abs_self _)
        _ = |(|(fderiv ℝ fn x).det| - |(fderiv ℝ f x).det|)| * |φ (fn x)| +
              |(fderiv ℝ f x).det| * |φ (fn x) - φ (f x)| := by
            simp only [abs_mul, abs_abs]
    calc
      |(fderiv ℝ fn x).det| * φ (fn x)
        ≤ |(|(fderiv ℝ fn x).det| - |(fderiv ℝ f x).det|)| * |φ (fn x)| +
            |(fderiv ℝ f x).det| * |φ (fn x) - φ (f x)| := h_tri
      _ ≤ (2 * ‖fderiv ℝ fn x - fderiv ℝ f x‖ ^ 2 +
            4 * Cf * ‖fderiv ℝ fn x - fderiv ℝ f x‖) * M +
            Cdet * ((K : ℝ) * ‖fn x - f x‖) := by
          gcongr
          · exact hM_bd (fn x)
          · exact hCdet_bd x hx_cl
      _ = M * (2 * ‖fderiv ℝ fn x - fderiv ℝ f x‖ ^ 2 +
            4 * Cf * ‖fderiv ℝ fn x - fderiv ℝ f x‖) +
            Cdet * (K : ℝ) * ‖fn x - f x‖ := by ring
  have h_mono : ∫ x in Ω₁, |(fderiv ℝ fn x).det| * φ (fn x) ≤
      ∫ x in Ω₁, (M * (2 * ‖fderiv ℝ fn x - fderiv ℝ f x‖ ^ 2 +
        4 * Cf * ‖fderiv ℝ fn x - fderiv ℝ f x‖) +
        Cdet * (K : ℝ) * ‖fn x - f x‖) :=
    setIntegral_mono_on h_int_lhs h_int_rhs hΩ₁_open.measurableSet h_pt
  have h_split : ∫ x in Ω₁, (M * (2 * ‖fderiv ℝ fn x - fderiv ℝ f x‖ ^ 2 +
        4 * Cf * ‖fderiv ℝ fn x - fderiv ℝ f x‖) +
        Cdet * (K : ℝ) * ‖fn x - f x‖) =
      M * (2 * (∫ x in Ω₁, ‖fderiv ℝ fn x - fderiv ℝ f x‖ ^ 2) +
        4 * Cf * (∫ x in Ω₁, ‖fderiv ℝ fn x - fderiv ℝ f x‖)) +
        Cdet * (K : ℝ) * (∫ x in Ω₁, ‖fn x - f x‖) := by
    have h_int_d2_m : Integrable (fun x => 2 * ‖fderiv ℝ fn x - fderiv ℝ f x‖ ^ 2)
        (volume.restrict Ω₁) := h_int_d2.const_mul 2
    have h_int_d1_m : Integrable (fun x => 4 * Cf * ‖fderiv ℝ fn x - fderiv ℝ f x‖)
        (volume.restrict Ω₁) := h_int_d1.const_mul (4 * Cf)
    have h_int_inner : Integrable (fun x => 2 * ‖fderiv ℝ fn x - fderiv ℝ f x‖ ^ 2 +
        4 * Cf * ‖fderiv ℝ fn x - fderiv ℝ f x‖) (volume.restrict Ω₁) :=
      h_int_d2_m.add h_int_d1_m
    have h_int_left : Integrable (fun x => M * (2 * ‖fderiv ℝ fn x - fderiv ℝ f x‖ ^ 2 +
        4 * Cf * ‖fderiv ℝ fn x - fderiv ℝ f x‖)) (volume.restrict Ω₁) :=
      h_int_inner.const_mul M
    have h_int_right : Integrable (fun x => Cdet * (K : ℝ) * ‖fn x - f x‖)
        (volume.restrict Ω₁) := h_int_f1.const_mul (Cdet * (K : ℝ))
    rw [integral_add h_int_left h_int_right, integral_const_mul, integral_const_mul,
      integral_add h_int_d2_m h_int_d1_m, integral_const_mul, integral_const_mul]
  have h_l2_df : ∫ x in Ω₁, ‖fderiv ℝ fn x - fderiv ℝ f x‖ ≤
      Real.sqrt (volume.real Ω₁) *
        Real.sqrt (∫ x in Ω₁, ‖fderiv ℝ fn x - fderiv ℝ f x‖ ^ 2) := by
    simpa only [abs_norm] using
      integral_abs_le_l2 hΩ₁_open.measurableSet hΩ₁_bd h_diff_df
  have h_l2_f : ∫ x in Ω₁, ‖fn x - f x‖ ≤
      Real.sqrt (volume.real Ω₁) * Real.sqrt (∫ x in Ω₁, ‖fn x - f x‖ ^ 2) := by
    simpa only [abs_norm] using
      integral_abs_le_l2 hΩ₁_open.measurableSet hΩ₁_bd h_diff_f
  refine (h_mono.trans_eq h_split).trans ?_
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left h_l2_f (mul_nonneg hCdet_nn (NNReal.coe_nonneg K)))
  refine mul_le_mul_of_nonneg_left ?_ hM_nn
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h_l2_df (by linarith))

end

end OMA.P_mo_370461

section

open MeasureTheory Set Filter
open scoped Topology NNReal RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_370461.main := by
  intro Ω₁ Ω₂ hΩ₁_open hΩ₂_open _ _ hΩ₁_bd _ _ _ hΩ₁_c1 _ f_n f hf_n_cd hf_n_bij _ hf_cd
    _ hf_n_l2 hf_n_dl2
  by_contra h_not_surj
  have hΩ₁_cpt : IsCompact (closure Ω₁) := hΩ₁_bd.isCompact_closure
  have hf_cont : ContinuousOn f (closure Ω₁) := fun x hx =>
    ((hf_cd x hx).continuousAt).continuousWithinAt
  have hf_img_cpt : IsCompact (f '' closure Ω₁) := hΩ₁_cpt.image_of_continuousOn hf_cont
  have hf_img_closed : IsClosed (f '' closure Ω₁) := hf_img_cpt.isClosed
  obtain ⟨y₀, hy₀_Ω₂, hy₀_not⟩ : ∃ y₀ ∈ Ω₂, y₀ ∉ f '' closure Ω₁ := by
    by_contra h_all
    push Not at h_all
    exact h_not_surj (hf_img_closed.closure_subset_iff.mpr h_all)
  have hU_open : IsOpen (Ω₂ \ (f '' closure Ω₁)) := hΩ₂_open.sdiff hf_img_closed
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hU_open y₀ ⟨hy₀_Ω₂, hy₀_not⟩
  let b : ContDiffBump y₀ := ⟨r / 2, r, half_pos hr_pos, half_lt_self hr_pos⟩
  let φ : OMA.P_mo_370461.E2 → ℝ := b.normed volume
  have hφ_nonneg : ∀ y, 0 ≤ φ y := b.nonneg_normed
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := b.contDiff_normed
  have hφ_cont : Continuous φ := b.continuous_normed
  have hφ_supp : Function.support φ ⊆ Metric.ball y₀ r := by
    intro y hy
    change b y / ∫ z, b z ≠ 0 at hy
    have hby : b y ≠ 0 := fun h => hy (by simp [h])
    rw [← b.support_eq]
    exact hby
  have hφ_int : ∫ y, φ y = 1 := b.integral_normed
  have hφ_cpt : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y₀ r)
      (hφ_supp.trans Metric.ball_subset_closedBall)
  have hφ_f_zero : ∀ x ∈ closure Ω₁, φ (f x) = 0 := by
    intro x hx
    by_contra hne
    have hx_ball : f x ∈ Metric.ball y₀ r := hφ_supp hne
    exact (hr_ball hx_ball).2 ⟨x, hx, rfl⟩
  obtain ⟨M, hM_nn, hM_bd⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ y, |φ y| ≤ M := by
    obtain ⟨M, hM⟩ := hφ_cpt.exists_bound_of_continuous hφ_cont
    refine ⟨max M 0, le_max_right _ _, fun y => (le_trans ?_ (le_max_left _ _))⟩
    simpa [Real.norm_eq_abs] using hM y
  obtain ⟨K, hK_lip⟩ := hφ_cd.lipschitzWith_of_hasCompactSupport hφ_cpt (by simp)
  have h_df_cont : ContinuousOn (fderiv ℝ f) (closure Ω₁) := fun x hx =>
    ((hf_cd x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt
  obtain ⟨Cf, hCf_nn, hCf_bd⟩ : ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ x ∈ closure Ω₁, ‖fderiv ℝ f x‖ ≤ Cf := by
    by_cases hne : (closure Ω₁).Nonempty
    · obtain ⟨Cf, hCf⟩ := hΩ₁_cpt.exists_bound_of_continuousOn h_df_cont
      exact ⟨max Cf 0, le_max_right _ _, fun x hx => (hCf x hx).trans (le_max_left _ _)⟩
    · rw [not_nonempty_iff_eq_empty] at hne
      exact ⟨0, le_rfl, fun x hx => False.elim (by rw [hne] at hx; exact hx)⟩
  obtain ⟨Cdet, hCdet_nn, hCdet_bd⟩ :
      ∃ Cdet : ℝ, 0 ≤ Cdet ∧ ∀ x ∈ closure Ω₁, |(fderiv ℝ f x).det| ≤ Cdet :=
    OMA.P_mo_370461.continuousOn_bound_of_compact hΩ₁_cpt
      (ContinuousLinearMap.continuous_det.comp_continuousOn h_df_cont)
  have h_front_zero : volume (frontier Ω₁) = 0 :=
    OMA.P_mo_370461.frontier_eq_zero_of_c1 Ω₁ hΩ₁_bd hΩ₁_c1
  have h_ae_eq : closure Ω₁ =ᵐ[volume] Ω₁ := by
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · have h_eq : closure Ω₁ \ Ω₁ = frontier Ω₁ := by rw [frontier, hΩ₁_open.interior_eq]
      rwa [h_eq]
    · rw [Set.sdiff_eq_empty.mpr subset_closure, measure_empty]
  have h_int_one : ∀ n : ℕ,
      ∫ x in Ω₁, |(fderiv ℝ (f_n n) x).det| * φ (f_n n x) = 1 := by
    intro n
    have h_cov : ∫ y in closure Ω₂, φ y =
        ∫ x in closure Ω₁, |(fderiv ℝ (f_n n) x).det| * φ (f_n n x) := by
      rw [← (hf_n_bij n).image_eq]
      simpa [smul_eq_mul] using
        integral_image_eq_integral_abs_det_fderiv_smul volume isClosed_closure.measurableSet
          (fun x hx => ((hf_n_cd n x hx).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
          (hf_n_bij n).injOn φ
    have h_lhs : ∫ y in closure Ω₂, φ y = 1 := by
      rw [← hφ_int]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
      by_contra hne
      exact hy (subset_closure (hr_ball (hφ_supp hne)).1)
    have h_rhs : ∫ x in closure Ω₁, |(fderiv ℝ (f_n n) x).det| * φ (f_n n x) =
        ∫ x in Ω₁, |(fderiv ℝ (f_n n) x).det| * φ (f_n n x) :=
      setIntegral_congr_set h_ae_eq
    linarith [h_cov, h_lhs, h_rhs]
  let err : ℕ → ℝ := fun n =>
    M * (2 * (∫ x in Ω₁, ‖fderiv ℝ (f_n n) x - fderiv ℝ f x‖ ^ 2) +
      4 * Cf * (Real.sqrt (volume.real Ω₁) *
        Real.sqrt (∫ x in Ω₁, ‖fderiv ℝ (f_n n) x - fderiv ℝ f x‖ ^ 2))) +
    Cdet * (K : ℝ) * (Real.sqrt (volume.real Ω₁) *
      Real.sqrt (∫ x in Ω₁, ‖f_n n x - f x‖ ^ 2))
  have h_bound_int : ∀ n : ℕ,
      ∫ x in Ω₁, |(fderiv ℝ (f_n n) x).det| * φ (f_n n x) ≤ err n := fun n =>
    OMA.P_mo_370461.bound_int_step hΩ₁_open hΩ₁_bd (hf_n_cd n) hf_cd hφ_cont hφ_f_zero
      hM_nn hM_bd hCf_nn hCf_bd hCdet_nn hCdet_bd hK_lip
  have h_err_tend : Tendsto err atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => Real.sqrt (∫ x in Ω₁, ‖fderiv ℝ (f_n n) x - fderiv ℝ f x‖ ^ 2))
        atTop (𝓝 (Real.sqrt 0)) := (Real.continuous_sqrt.tendsto 0).comp hf_n_dl2
    have h2 : Tendsto (fun n => Real.sqrt (∫ x in Ω₁, ‖f_n n x - f x‖ ^ 2))
        atTop (𝓝 (Real.sqrt 0)) := (Real.continuous_sqrt.tendsto 0).comp hf_n_l2
    rw [Real.sqrt_zero] at h1 h2
    have h_comb : Tendsto err atTop
        (𝓝 (M * (2 * 0 + 4 * Cf * (Real.sqrt (volume.real Ω₁) * 0)) +
          Cdet * (K : ℝ) * (Real.sqrt (volume.real Ω₁) * 0))) :=
      ((tendsto_const_nhds.mul ((tendsto_const_nhds.mul hf_n_dl2).add
        (tendsto_const_nhds.mul (tendsto_const_nhds.mul h1)))).add
        (tendsto_const_nhds.mul (tendsto_const_nhds.mul h2)))
    simpa using h_comb
  have h_one_le : ∀ n : ℕ, 1 ≤ err n := fun n => (h_int_one n).symm.le.trans (h_bound_int n)
  have h_one_le_zero : (1 : ℝ) ≤ 0 := ge_of_tendsto h_err_tend (Eventually.of_forall h_one_le)
  norm_num at h_one_le_zero

end
