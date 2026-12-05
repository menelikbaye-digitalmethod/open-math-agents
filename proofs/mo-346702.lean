import OMAStatements.S_mo_346702

open OMA.S_mo_346702 MeasureTheory
open scoped Gradient InnerProductSpace Topology

private lemma integrable_mul_u {d : ℕ} (f : LipFun d) {u : Rd d → ℝ}
    (hu : Integrable (fun x => u x * (1 + ‖x‖))) :
    Integrable (fun x => f x * u x) := by
  obtain ⟨K, hh⟩ := f.2
  have hu_meas : AEStronglyMeasurable u := by
    have h1 : AEStronglyMeasurable (fun x => u x * (1 + ‖x‖) * (1 + ‖x‖)⁻¹) :=
      hu.aestronglyMeasurable.mul (by fun_prop)
    refine h1.congr (ae_of_all _ fun x => ?_)
    have hp : (1 : ℝ) + ‖x‖ ≠ 0 := by positivity
    field_simp [hp]
  have hmeas : AEStronglyMeasurable (fun x => f x * u x) :=
    hh.continuous.aestronglyMeasurable.mul hu_meas
  let M : ℝ := max |f 0| (K : ℝ)
  refine (hu.norm.const_mul M).mono' hmeas (ae_of_all _ fun x => ?_)
  have hfx : |f x| ≤ M * (1 + ‖x‖) := by
    have hd : dist (f x) (f 0) ≤ K * dist x 0 := hh.dist_le_mul x 0
    rw [Real.dist_eq, dist_zero_right] at hd
    calc |f x| = |(f x - f 0) + f 0| := by ring_nf
      _ ≤ |f x - f 0| + |f 0| := abs_add_le _ _
      _ ≤ K * ‖x‖ + |f 0| := add_le_add hd le_rfl
      _ ≤ M * ‖x‖ + M * 1 := by
        gcongr
        · exact le_max_right _ _
        · rw [mul_one]; exact le_max_left _ _
      _ = M * (1 + ‖x‖) := by ring
  have hp : 0 ≤ 1 + ‖x‖ := by positivity
  calc ‖f x * u x‖ = |f x| * |u x| := by simp [Real.norm_eq_abs]
    _ ≤ (M * (1 + ‖x‖)) * |u x| := mul_le_mul_of_nonneg_right hfx (abs_nonneg _)
    _ = M * ‖u x * (1 + ‖x‖)‖ := by
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
      ring

private lemma integrable_inner_grad_w {d : ℕ} (f : LipFun d)
    {w : Rd d → Rd d} (hw : Integrable w) :
    Integrable (fun x => ⟪∇ f x, w x⟫_ℝ) := by
  obtain ⟨K, hh⟩ := f.2
  have hgrad_meas : Measurable (∇ (f : Rd d → ℝ)) :=
    (InnerProductSpace.toDual ℝ (Rd d)).symm.continuous.measurable.comp
      (measurable_fderiv ℝ (f : Rd d → ℝ))
  have hmeas : AEStronglyMeasurable (fun x => ⟪∇ f x, w x⟫_ℝ) :=
    hgrad_meas.aestronglyMeasurable.inner hw.aestronglyMeasurable
  refine (hw.norm.const_mul (K : ℝ)).mono' hmeas (ae_of_all _ fun x => ?_)
  have h1 : ‖∇ (f : Rd d → ℝ) x‖ ≤ K := by
    rw [gradient, LinearIsometryEquiv.norm_map]
    exact norm_fderiv_le_of_lipschitz ℝ hh
  calc ‖⟪∇ f x, w x⟫_ℝ‖
      ≤ ‖∇ (f : Rd d → ℝ) x‖ * ‖w x‖ := norm_inner_le_norm _ _
    _ ≤ (K : ℝ) * ‖w x‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

private noncomputable def luMap (d : ℕ) (u : Rd d → ℝ)
    (hu : Integrable (fun x => u x * (1 + ‖x‖))) : LipFun d →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f x * u x
  map_add' f g := by
    have : (fun x => (f + g) x * u x) = fun x => f x * u x + g x * u x := by
      ext x; change (f x + g x) * u x = _; ring
    rw [this, integral_add (integrable_mul_u f hu) (integrable_mul_u g hu)]
  map_smul' c f := by
    have : (fun x => (c • f) x * u x) = fun x => c * (f x * u x) := by
      ext x; change (c * f x) * u x = _; ring
    rw [this, integral_const_mul, smul_eq_mul, RingHom.id_apply]

private noncomputable def lwMap (d : ℕ) (w : Rd d → Rd d) (hw : Integrable w) :
    LipFun d →ₗ[ℝ] ℝ where
  toFun f := ∫ x, ⟪∇ f x, w x⟫_ℝ
  map_add' f g := by
    obtain ⟨Kf, hf⟩ := f.2
    obtain ⟨Kg, hg⟩ := g.2
    have hcongr : (∫ x, ⟪∇ (f + g) x, w x⟫_ℝ) =
        ∫ x, (⟪∇ f x, w x⟫_ℝ + ⟪∇ g x, w x⟫_ℝ) := by
      refine integral_congr_ae ?_
      filter_upwards [hf.ae_differentiableAt, hg.ae_differentiableAt] with x hfx hgx
      simp only [inner_gradient_left]
      change fderiv ℝ ((f : Rd d → ℝ) + (g : Rd d → ℝ)) x (w x) =
        fderiv ℝ (f : Rd d → ℝ) x (w x) + fderiv ℝ (g : Rd d → ℝ) x (w x)
      rw [fderiv_add hfx hgx, add_apply]
    rw [hcongr, integral_add (integrable_inner_grad_w f hw) (integrable_inner_grad_w g hw)]
  map_smul' c f := by
    obtain ⟨Kf, hf⟩ := f.2
    have hcongr : (∫ x, ⟪∇ (c • f) x, w x⟫_ℝ) = ∫ x, c * ⟪∇ f x, w x⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [hf.ae_differentiableAt] with x hfx
      simp only [inner_gradient_left]
      change fderiv ℝ (c • (f : Rd d → ℝ)) x (w x) = c * fderiv ℝ (f : Rd d → ℝ) x (w x)
      rw [fderiv_const_smul hfx, smul_apply, smul_eq_mul]
    rw [hcongr, integral_const_mul, smul_eq_mul, RingHom.id_apply]

private lemma linear_comb_of_iInf_ker_le {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [DecidableEq ι] (φ : ι → (E →ₗ[ℝ] ℝ)) (ψ : E →ₗ[ℝ] ℝ) (s : Finset ι)
    (h : (⨅ i ∈ s, LinearMap.ker (φ i)) ≤ LinearMap.ker ψ) :
    ∃ c : ι → ℝ, ψ = ∑ i ∈ s, c i • φ i := by
  induction s using Finset.induction_on generalizing ψ with
  | empty =>
    refine ⟨0, ?_⟩
    ext x
    have hx : x ∈ (⨅ i ∈ (∅ : Finset ι), LinearMap.ker (φ i)) := by simp
    have hψ := h hx
    simp only [LinearMap.mem_ker] at hψ
    simp [hψ]
  | @insert a s ha ih =>
    let K : Submodule ℝ E := ⨅ i ∈ s, LinearMap.ker (φ i)
    by_cases hKa : K ≤ LinearMap.ker (φ a)
    · have h' : K ≤ LinearMap.ker ψ := by
        intro x hx
        refine h ?_
        simp only [Submodule.mem_iInf, Finset.mem_insert]
        rintro i (rfl | hi)
        · exact hKa hx
        · simp only [K, Submodule.mem_iInf] at hx
          exact hx i hi
      obtain ⟨c, hc⟩ := ih ψ h'
      refine ⟨fun i => if i = a then 0 else c i, ?_⟩
      rw [Finset.sum_insert ha, hc]
      simp only [↓reduceIte, zero_smul, zero_add]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hia : i ≠ a := fun hia => ha (hia ▸ hi)
      simp [hia]
    · rw [SetLike.not_le_iff_exists] at hKa
      obtain ⟨x₀, hx₀K, hx₀a⟩ := hKa
      rw [LinearMap.mem_ker] at hx₀a
      let α : ℝ := ψ x₀ / φ a x₀
      let ψ' : E →ₗ[ℝ] ℝ := ψ - α • φ a
      have hK' : K ≤ LinearMap.ker ψ' := by
        intro x hxK
        let y : E := x - (φ a x / φ a x₀) • x₀
        have hyK : y ∈ K := K.sub_mem hxK (K.smul_mem _ hx₀K)
        have hya : y ∈ LinearMap.ker (φ a) := by
          simp only [LinearMap.mem_ker, y, map_sub, map_smul, smul_eq_mul]
          field_simp [hx₀a]
          ring
        have hy_ins : y ∈ (⨅ i ∈ insert a s, LinearMap.ker (φ i)) := by
          simp only [Submodule.mem_iInf, Finset.mem_insert]
          rintro i (rfl | hi)
          · exact hya
          · simp only [K, Submodule.mem_iInf] at hyK
            exact hyK i hi
        have hyψ : ψ y = 0 := h hy_ins
        rw [LinearMap.mem_ker] at hya ⊢
        have hψ'y : ψ' y = 0 := by
          simp only [ψ', LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hyψ, hya,
            mul_zero, sub_zero]
        have hψ'x₀ : ψ' x₀ = 0 := by
          simp only [ψ', LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, α]
          field_simp [hx₀a]
          ring
        have hy' : ψ' x = ψ' y + (φ a x / φ a x₀) * ψ' x₀ := by
          simp only [y, map_sub, map_smul, smul_eq_mul]
          ring
        rw [hy', hψ'y, hψ'x₀, mul_zero, add_zero]
      obtain ⟨c, hc⟩ := ih ψ' hK'
      refine ⟨fun i => if i = a then α else c i, ?_⟩
      rw [Finset.sum_insert ha]
      have hsum : (∑ i ∈ s, (if i = a then α else c i) • φ i) = ∑ i ∈ s, c i • φ i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hia : i ≠ a := fun hia => ha (hia ▸ hi)
        simp [hia]
      rw [hsum, ← hc]
      simp only [↓reduceIte, ψ']
      abel

theorem OMA.solution : type_of% @OMA.S_mo_346702.main := by
  classical
  intro d T
  let coeCLM : LipFun d →L[ℝ] UniformSpace.Completion (LipFun d) :=
    { toFun := (↑)
      map_add' := UniformSpace.Completion.coe_add
      map_smul' := UniformSpace.Completion.coe_smul
      cont := UniformSpace.Completion.continuous_coe _ }
  let T₀ : LipFun d →L[ℝ] ℝ := T.comp coeCLM
  have hws : WithSeminorms (lipFamily d) :=
    (SeminormFamily.withSeminorms_iff_uniformSpace_eq_iInf (lipFamily d)).2 rfl
  have hmem : T₀ ⁻¹' Metric.ball 0 1 ∈ 𝓝 (0 : LipFun d) := by
    refine T₀.continuous.continuousAt.preimage_mem_nhds ?_
    simpa only [map_zero] using Metric.ball_mem_nhds (0 : ℝ) one_pos
  rw [hws.hasBasis_zero_ball.mem_iff] at hmem
  rcases hmem with ⟨⟨s, r⟩, hr, hsub⟩
  dsimp only at hr hsub
  let φ : AdmissibleWeight d ⊕ AdmissibleWeight d → (LipFun d →ₗ[ℝ] ℝ) :=
    Sum.elim (fun p => luMap d p.1.1 p.2.1) (fun p => lwMap d p.1.2 p.2.2)
  let s' : Finset (AdmissibleWeight d ⊕ AdmissibleWeight d) := s.disjSum s
  have hker : (⨅ i ∈ s', LinearMap.ker (φ i)) ≤ LinearMap.ker T₀.toLinearMap := by
    intro f hf
    have hsup : (s.sup (lipFamily d)) f = 0 := by
      have hle : (s.sup (lipFamily d)) f ≤ 0 := by
        refine Seminorm.finset_sup_apply_le le_rfl fun p hp => ?_
        have h1 : φ (Sum.inl p) f = 0 := by
          simp only [Submodule.mem_iInf, s', Finset.mem_disjSum] at hf
          simpa [LinearMap.mem_ker] using hf (Sum.inl p) (Or.inl ⟨p, hp, rfl⟩)
        have h2 : φ (Sum.inr p) f = 0 := by
          simp only [Submodule.mem_iInf, s', Finset.mem_disjSum] at hf
          simpa [LinearMap.mem_ker] using hf (Sum.inr p) (Or.inr ⟨p, hp, rfl⟩)
        change |∫ x, f x * p.1.1 x| + |∫ x, ⟪∇ f x, p.1.2 x⟫_ℝ| ≤ 0
        have h1' : (∫ x, f x * p.1.1 x) = 0 := h1
        have h2' : (∫ x, ⟪∇ f x, p.1.2 x⟫_ℝ) = 0 := h2
        rw [h1', h2']
        simp
      exact le_antisymm hle (apply_nonneg _ _)
    rw [LinearMap.mem_ker]
    by_contra hT0
    have hball : (|T₀ f|⁻¹ • f) ∈ (s.sup (lipFamily d)).ball 0 r := by
      rw [Seminorm.mem_ball_zero, map_smul_eq_mul, hsup, mul_zero]
      exact hr
    have hlt := hsub hball
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero, map_smul, smul_eq_mul,
      abs_mul, abs_inv, abs_abs] at hlt
    rw [inv_mul_cancel₀ (abs_ne_zero.mpr (show T₀ f ≠ 0 from hT0))] at hlt
    exact lt_irrefl (1 : ℝ) hlt
  obtain ⟨c, hc⟩ := linear_comb_of_iInf_ker_le φ T₀.toLinearMap s' hker
  let u : Rd d → ℝ := fun x => ∑ p ∈ s, c (Sum.inl p) * p.1.1 x
  let w : Rd d → Rd d := fun x => ∑ p ∈ s, c (Sum.inr p) • p.1.2 x
  have hu : Integrable (fun x => u x * (1 + ‖x‖)) := by
    have heq : (fun x => u x * (1 + ‖x‖)) =
        fun x => ∑ p ∈ s, c (Sum.inl p) * (p.1.1 x * (1 + ‖x‖)) := by
      ext x
      simp only [u, Finset.sum_mul, mul_assoc]
    rw [heq]
    exact integrable_finsetSum s fun p _ => p.2.1.const_mul _
  have hw : Integrable w := by
    exact integrable_finsetSum s fun p _ => p.2.2.smul (c (Sum.inr p))
  refine ⟨u, w, hu, hw, fun f => ?_⟩
  have hT0 : T (f : UniformSpace.Completion (LipFun d)) = T₀ f := rfl
  rw [hT0]
  change T₀.toLinearMap f = pairing u w f
  rw [hc, LinearMap.sum_apply, Finset.sum_disjSum]
  have hu_eq : (∑ p ∈ s, (c (Sum.inl p) • φ (Sum.inl p)) f) = ∫ x, f x * u x := by
    have hsum : (fun x => f x * u x) = fun x => ∑ p ∈ s, c (Sum.inl p) * (f x * p.1.1 x) := by
      ext x
      simp only [u, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hsum, integral_finsetSum s fun p _ => (integrable_mul_u f p.2.1).const_mul _]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [LinearMap.smul_apply, smul_eq_mul, φ, Sum.elim_inl, luMap, LinearMap.coe_mk,
      AddHom.coe_mk, integral_const_mul]
  have hw_eq : (∑ p ∈ s, (c (Sum.inr p) • φ (Sum.inr p)) f) = ∫ x, ⟪∇ f x, w x⟫_ℝ := by
    have hsum : (fun x => ⟪∇ f x, w x⟫_ℝ) =
        fun x => ∑ p ∈ s, c (Sum.inr p) * ⟪∇ f x, p.1.2 x⟫_ℝ := by
      ext x
      simp only [w, inner_sum, real_inner_smul_right]
    rw [hsum, integral_finsetSum s fun p _ => (integrable_inner_grad_w f p.2.2).const_mul _]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [LinearMap.smul_apply, smul_eq_mul, φ, Sum.elim_inr, lwMap, LinearMap.coe_mk,
      AddHom.coe_mk, integral_const_mul]
  rw [hu_eq, hw_eq, pairing]
