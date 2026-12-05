import OMAStatements.S_mo_266811

open MeasureTheory MvPolynomial CompactlySupported
open scoped BoundedContinuousFunction

namespace OMA.P_mo_266811

private noncomputable abbrev Q4 := OMA.S_mo_266811.Quartic
private abbrev Surf := OMA.S_mo_266811.fermatQuartic

private lemma isHom_X_pow4 (i : Fin 3) :
    (MvPolynomial.X i ^ 4 : MvPolynomial (Fin 3) ℝ) ∈ Q4 := by
  intro d hd
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial] at hd
  split_ifs at hd with h
  · subst h
    simp [Finsupp.weight_apply]
  · exact absurd rfl hd

private noncomputable def quarticNormPoly : Q4 :=
  ⟨MvPolynomial.X 0 ^ 4 + MvPolynomial.X 1 ^ 4 + MvPolynomial.X 2 ^ 4,
    Submodule.add_mem _ (Submodule.add_mem _ (isHom_X_pow4 0) (isHom_X_pow4 1))
      (isHom_X_pow4 2)⟩

private lemma isClosed_Surf : IsClosed Surf :=
  isClosed_eq (by fun_prop) continuous_const

private lemma isCompact_Surf : IsCompact Surf := by
  have hsub : Surf ⊆ Metric.closedBall (0 : Fin 3 → ℝ) 1 := by
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have h4 : v i ^ 4 ≤ 1 := by
      change v 0 ^ 4 + v 1 ^ 4 + v 2 ^ 4 = 1 at hv
      match i with
      | 0 => nlinarith [sq_nonneg (v 1 ^ 2), sq_nonneg (v 2 ^ 2)]
      | 1 => nlinarith [sq_nonneg (v 0 ^ 2), sq_nonneg (v 2 ^ 2)]
      | 2 => nlinarith [sq_nonneg (v 0 ^ 2), sq_nonneg (v 1 ^ 2)]
    have h2 : v i ^ 2 ≤ 1 := by nlinarith [sq_nonneg (v i ^ 2 - 1)]
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by nlinarith, by nlinarith⟩
  exact (isCompact_closedBall (0 : Fin 3 → ℝ) 1).of_isClosed_subset isClosed_Surf hsub

private instance instCompactSpaceSurf : CompactSpace Surf :=
  isCompact_iff_compactSpace.mp isCompact_Surf

private lemma eval_continuous (p : MvPolynomial (Fin 3) ℝ) :
    Continuous (fun v : Fin 3 → ℝ => MvPolynomial.eval v p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq =>
    simp_rw [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp_rw [map_mul, eval_X]
    exact hp.mul (continuous_apply i)

private lemma eval_smul_quartic (g : Q4) (c : ℝ) (v : Fin 3 → ℝ) :
    MvPolynomial.eval (c • v) g.1 = c ^ 4 * MvPolynomial.eval v g.1 := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i : Fin 3, d i = 4 := by
    have hhom : (Finsupp.weight (1 : Fin 3 → ℕ)) d = 4 := g.2 (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hhom
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg]
  ring

private noncomputable def res : Q4 →ₗ[ℝ] (Surf →ᵇ ℝ) where
  toFun g :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun v => MvPolynomial.eval v.1 g.1, (eval_continuous g.1).comp continuous_subtype_val⟩
  map_add' g₁ g₂ := by ext v; simp
  map_smul' c g := by ext v; simp

private lemma res_quarticNormPoly : res quarticNormPoly = 1 := by
  ext v
  have hv : v.1 0 ^ 4 + v.1 1 ^ 4 + v.1 2 ^ 4 = 1 := v.2
  simpa [res, quarticNormPoly] using hv

private lemma abs_eval_le_norm_res (g : Q4) (v : Fin 3 → ℝ) :
    |MvPolynomial.eval v g.1| ≤ ‖res g‖ * MvPolynomial.eval v quarticNormPoly.1 := by
  set s : ℝ := v 0 ^ 4 + v 1 ^ 4 + v 2 ^ 4
  have hs_eq : MvPolynomial.eval v quarticNormPoly.1 = s := by
    simp [quarticNormPoly, s]
  rw [hs_eq]
  have hs_nonneg : 0 ≤ s := by
    dsimp only [s]
    nlinarith [sq_nonneg (v 0 ^ 2), sq_nonneg (v 1 ^ 2), sq_nonneg (v 2 ^ 2)]
  rcases eq_or_lt_of_le hs_nonneg with hs0 | hspos
  · have hv0 : v = 0 := by
      funext i
      have h4 : v i ^ 4 = 0 := by
        dsimp only [s] at hs0
        match i with
        | 0 => nlinarith [sq_nonneg (v 0 ^ 2), sq_nonneg (v 1 ^ 2), sq_nonneg (v 2 ^ 2)]
        | 1 => nlinarith [sq_nonneg (v 0 ^ 2), sq_nonneg (v 1 ^ 2), sq_nonneg (v 2 ^ 2)]
        | 2 => nlinarith [sq_nonneg (v 0 ^ 2), sq_nonneg (v 1 ^ 2), sq_nonneg (v 2 ^ 2)]
      exact (pow_eq_zero_iff (by norm_num : 4 ≠ 0)).mp h4
    have hg0 : MvPolynomial.eval v g.1 = 0 := by
      have h := eval_smul_quartic g 0 v
      simpa [hv0] using h
    simp [hg0, ← hs0]
  · set r : ℝ := s ^ ((4 : ℝ)⁻¹)
    have hr_pos : 0 < r := Real.rpow_pos_of_pos hspos _
    have hr4 : r ^ 4 = s := by
      dsimp only [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hspos.le]
      norm_num
    set u : Fin 3 → ℝ := r⁻¹ • v
    have hu : u ∈ Surf := by
      change (r⁻¹ * v 0) ^ 4 + (r⁻¹ * v 1) ^ 4 + (r⁻¹ * v 2) ^ 4 = 1
      have : (r⁻¹ * v 0) ^ 4 + (r⁻¹ * v 1) ^ 4 + (r⁻¹ * v 2) ^ 4 = (r ^ 4)⁻¹ * s := by
        dsimp only [s]
        ring
      rw [this, hr4, inv_mul_cancel₀ hspos.ne']
    have hv_eq : v = r • u := by
      simp [u, smul_smul, mul_inv_cancel₀ hr_pos.ne']
    have hev : MvPolynomial.eval v g.1 = s * MvPolynomial.eval u g.1 := by
      rw [hv_eq, eval_smul_quartic, hr4]
    have hbound : |MvPolynomial.eval u g.1| ≤ ‖res g‖ := by
      simpa [res, Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm (res g) ⟨u, hu⟩
    rw [hev, abs_mul, abs_of_pos hspos, mul_comm]
    exact mul_le_mul_of_nonneg_right hbound hspos.le

private lemma exists_measure_on_surf (T : Q4 →ₗ[ℝ] ℝ)
    (hpos : ∀ g : Q4, g ≠ 0 → (∀ v : Fin 3 → ℝ, 0 ≤ MvPolynomial.eval v g.1) → 0 < T g)
    (hnorm : T quarticNormPoly = 1) :
    ∃ (μ : Measure Surf) (_ : IsProbabilityMeasure μ),
      ∀ g : Q4, ∫ v : Surf, MvPolynomial.eval v.1 g.1 ∂μ = T g := by
  have hT_nonneg : ∀ g : Q4, (∀ v : Fin 3 → ℝ, 0 ≤ MvPolynomial.eval v g.1) → 0 ≤ T g := by
    intro g hg
    by_cases h0 : g = 0
    · simp [h0]
    · exact (hpos g h0 hg).le
  have hT_bound : ∀ g : Q4, |T g| ≤ ‖res g‖ := by
    intro g
    set M := ‖res g‖
    have hsub : 0 ≤ T (M • quarticNormPoly - g) := by
      refine hT_nonneg _ fun v => ?_
      have h1 := (abs_le.mp (abs_eval_le_norm_res g v)).2
      simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower, map_sub,
        MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
      linarith
    have hadd : 0 ≤ T (M • quarticNormPoly + g) := by
      refine hT_nonneg _ fun v => ?_
      have h1 := (abs_le.mp (abs_eval_le_norm_res g v)).1
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, map_add,
        MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
      linarith
    simp only [map_sub, map_add, map_smul, smul_eq_mul, hnorm, mul_one] at hsub hadd
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hT_congr : ∀ {g₁ g₂ : Q4}, res g₁ = res g₂ → T g₁ = T g₂ := by
    intro g₁ g₂ h
    have h0 := hT_bound (g₁ - g₂)
    rw [map_sub res, h, sub_self, norm_zero, abs_nonpos_iff, map_sub, sub_eq_zero] at h0
    exact h0
  let S : Subspace ℝ (Surf →ᵇ ℝ) := LinearMap.range res
  let L₀_lin : S →ₗ[ℝ] ℝ :=
    { toFun := fun f => T f.2.choose
      map_add' := fun f₁ f₂ => by
        rw [← map_add]
        refine hT_congr ?_
        rw [map_add, f₁.2.choose_spec, f₂.2.choose_spec]
        exact (f₁ + f₂).2.choose_spec
      map_smul' := fun c f => by
        simp only [RingHom.id_apply, ← map_smul]
        refine hT_congr ?_
        rw [map_smul, f.2.choose_spec]
        exact (c • f).2.choose_spec }
  obtain ⟨L, hL_ext, hL_le⟩ :=
    exists_extension_of_le_sublinear (⟨S, L₀_lin⟩ : (Surf →ᵇ ℝ) →ₗ.[ℝ] ℝ) (fun f => ‖f‖)
      (fun c hc f => by rw [norm_smul, Real.norm_of_nonneg hc.le])
      (fun f₁ f₂ => norm_add_le f₁ f₂)
      (fun f => by
        have hf := f.2.choose_spec
        have hb := (abs_le.mp (hT_bound f.2.choose)).2
        simpa [L₀_lin, hf] using hb)
  have hL_res : ∀ g : Q4, L (res g) = T g := by
    intro g
    have h1 := hL_ext ⟨res g, g, rfl⟩
    refine h1.trans (hT_congr ?_)
    exact (⟨res g, g, rfl⟩ : S).2.choose_spec
  have hL_one : L 1 = 1 := by
    rw [← res_quarticNormPoly, hL_res, hnorm]
  have hL_nonneg : ∀ f : Surf →ᵇ ℝ, (∀ x : Surf, 0 ≤ f x) → 0 ≤ L f := by
    intro f hf
    set M := ‖f‖
    have hM_nonneg : 0 ≤ M := norm_nonneg f
    have hdiff_norm : ‖M • (1 : Surf →ᵇ ℝ) - f‖ ≤ M := by
      rw [BoundedContinuousFunction.norm_le hM_nonneg]
      intro x
      have hfx : f x ≤ M := by
        simpa [Real.norm_eq_abs, abs_of_nonneg (hf x)] using
          BoundedContinuousFunction.norm_coe_le_norm f x
      have h0 : 0 ≤ M - f x := sub_nonneg.mpr hfx
      have hle : M - f x ≤ M := sub_le_self M (hf x)
      simpa [Real.norm_eq_abs, abs_of_nonneg h0] using hle
    have hbound : L (M • (1 : Surf →ᵇ ℝ) - f) ≤ M :=
      (hL_le _).trans hdiff_norm
    simp only [map_sub, map_smul, smul_eq_mul, hL_one, mul_one] at hbound
    linarith
  let Λ : C_c(Surf, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f => L (BoundedContinuousFunction.mkOfCompact f.toContinuousMap)
      map_add' := fun f g => by
        rw [← map_add]
        congr 1
      map_smul' := fun c f => by
        simp only [RingHom.id_apply, ← map_smul]
        congr 1
      monotone' := fun f g hfg => by
        have h : 0 ≤ L (BoundedContinuousFunction.mkOfCompact g.toContinuousMap -
            BoundedContinuousFunction.mkOfCompact f.toContinuousMap) :=
          hL_nonneg _ fun x => sub_nonneg.mpr (hfg x)
        rw [map_sub] at h
        linarith }
  let μ : Measure Surf := RealRMK.rieszMeasure Λ
  let oneCc : C_c(Surf, ℝ) := ⟨1, HasCompactSupport.of_compactSpace _⟩
  have hΛ_one : Λ oneCc = 1 := by
    have h1 : BoundedContinuousFunction.mkOfCompact oneCc.toContinuousMap = (1 : Surf →ᵇ ℝ) := by
      ext x
      rfl
    change L (BoundedContinuousFunction.mkOfCompact oneCc.toContinuousMap) = 1
    rw [h1, hL_one]
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨le_antisymm ?_ ?_⟩
    · calc
        μ Set.univ ≤ ENNReal.ofReal (Λ oneCc) :=
          RealRMK.rieszMeasure_le_of_eq_one Λ (f := oneCc) (fun _ => zero_le_one)
            isCompact_univ (fun _ _ => rfl)
        _ = 1 := by simp [hΛ_one]
    · calc
        (1 : ENNReal) = ENNReal.ofReal (Λ oneCc) := by simp [hΛ_one]
        _ ≤ μ Set.univ :=
          RealRMK.le_rieszMeasure_tsupport_subset Λ (f := oneCc)
            (fun _ => ⟨zero_le_one, le_rfl⟩) (Set.subset_univ _)
  refine ⟨μ, hprob, fun g => ?_⟩
  let fg : C_c(Surf, ℝ) := ⟨(res g).toContinuousMap, HasCompactSupport.of_compactSpace _⟩
  have hfg_eq : BoundedContinuousFunction.mkOfCompact fg.toContinuousMap = res g := by
    ext x
    rfl
  have hint := RealRMK.integral_rieszMeasure Λ fg
  change ∫ v : Surf, MvPolynomial.eval v.1 g.1 ∂μ =
    L (BoundedContinuousFunction.mkOfCompact fg.toContinuousMap) at hint
  rw [hint, hfg_eq, hL_res]

private lemma exists_measure (T : Q4 →ₗ[ℝ] ℝ)
    (hpos : ∀ g : Q4, g ≠ 0 → (∀ p : Fin 3 → ℝ, 0 ≤ MvPolynomial.eval p g.1) → 0 < T g)
    (hnorm : ∀ g : Q4, g.1 = MvPolynomial.X 0 ^ 4 + MvPolynomial.X 1 ^ 4 + MvPolynomial.X 2 ^ 4 →
      T g = 1) :
    ∃ μ : Measure (Fin 3 → ℝ), IsProbabilityMeasure μ ∧ μ Surfᶜ = 0 ∧
      ∀ g : Q4, ∫ p, MvPolynomial.eval p g.1 ∂μ = T g := by
  obtain ⟨μ_S, hprob_S, hint_S⟩ := exists_measure_on_surf T hpos (hnorm quarticNormPoly rfl)
  refine ⟨μ_S.map Subtype.val,
    Measure.isProbabilityMeasure_map continuous_subtype_val.measurable.aemeasurable, ?_, ?_⟩
  · rw [Measure.map_apply continuous_subtype_val.measurable isClosed_Surf.measurableSet.compl]
    have hempty : Subtype.val ⁻¹' Surfᶜ = (∅ : Set Surf) := by
      ext x
      simp [Surf]
    rw [hempty, measure_empty]
  · intro g
    rw [integral_map continuous_subtype_val.measurable.aemeasurable
      (eval_continuous g.1).aestronglyMeasurable]
    exact hint_S g

end OMA.P_mo_266811

theorem OMA.solution : type_of% @OMA.S_mo_266811.main :=
  OMA.P_mo_266811.exists_measure
