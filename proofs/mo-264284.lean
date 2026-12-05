import OMAStatements.S_mo_264284

/- Crux. For every n : ℕ, j : Fin n, and f g : Euclidean n → ℂ, if
   Integrable f, Integrable g, and IsRieszTransform j f g, then for every
   φ : SchwartzMap (Euclidean n) ℂ,
     Tendsto (fun k : ℕ => ∫ x, (heatKernel j k ⋆[ContinuousLinearMap.mul ℂ ℂ] f) x * φ x)
       atTop (𝓝 (∫ x, g x * φ x)).
-/

open OMA.S_mo_264284
open MeasureTheory Filter Set Function
open scoped MeasureTheory NNReal ENNReal Topology FourierTransform Convolution SchwartzMap RealInnerProductSpace

private theorem sharp_tendstoInMeasure {n : ℕ} {j : Fin n}
    {f g : Euclidean n → ℂ} (h : IsRieszTransform j f g) :
    TendstoInMeasure volume (fun ε => truncatedRiesz j ε f) (𝓝[Set.Ioi (0 : ℝ)] 0) g := by
  rw [tendstoInMeasure_iff_dist]
  intro δ hδ
  let t : ℝ≥0 := ⟨δ / 2, by positivity⟩
  have ht : (t : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (show t ≠ 0 by exact ne_of_gt (show 0 < δ / 2 by positivity))
  have hlim : Tendsto (fun ε : ℝ =>
      (t : ℝ≥0∞)⁻¹ * weakL1QuasiNorm (fun x => truncatedRiesz j ε f x - g x))
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul h
      (a := (t : ℝ≥0∞)⁻¹) (Or.inr (ENNReal.inv_ne_top.mpr ht))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) ?_
  intro ε
  have hset : {x | δ ≤ dist (truncatedRiesz j ε f x) (g x)} ⊆
      {x | (t : ℝ) < ‖truncatedRiesz j ε f x - g x‖} := by
    intro x hx
    change δ ≤ dist (truncatedRiesz j ε f x) (g x) at hx
    rw [dist_eq_norm] at hx
    change δ / 2 < _
    linarith
  apply (measure_mono hset).trans
  have hle := le_iSup (fun s : ℝ≥0 =>
    (s : ℝ≥0∞) * volume {x | (s : ℝ) < ‖truncatedRiesz j ε f x - g x‖}) t
  have hscaled :
      (t : ℝ≥0∞)⁻¹ * ((t : ℝ≥0∞) *
          volume {x | (t : ℝ) < ‖truncatedRiesz j ε f x - g x‖}) ≤
        (t : ℝ≥0∞)⁻¹ * weakL1QuasiNorm (fun x => truncatedRiesz j ε f x - g x) :=
    mul_le_mul_right hle _
  simpa only [ENNReal.inv_mul_cancel_left ht (by simp)] using hscaled

private noncomputable def symbol {n : ℕ} (j : Fin n) (ξ : Euclidean n) : ℂ :=
  -Complex.I * ((ξ.ofLp j / ‖ξ‖ : ℝ) : ℂ)

private noncomputable def gaussian {n : ℕ} (a : ℝ) (x : Euclidean n) : ℂ :=
  (Real.exp (-a * ‖x‖ ^ 2) : ℝ)

private theorem gaussian_integrable {n : ℕ} {a : ℝ} (ha : 0 < a) :
    Integrable (gaussian (n := n) a) := by
  change Integrable (fun x : Euclidean n => (Real.exp (-a * ‖x‖ ^ 2) : ℂ))
  simpa [Complex.ofReal_exp] using
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := Euclidean n) (b := (a : ℂ)) (show 0 < (a : ℂ).re from ha) 0 0

private theorem gaussian_norm_moment_bound {n : ℕ} (x : Euclidean n) :
    ‖x‖ * ‖gaussian Real.pi x‖ ≤ ‖gaussian (Real.pi / 2) x‖ := by
  have hhalf : 1 ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hexp : ‖x‖ ≤ Real.exp (Real.pi / 2 * ‖x‖ ^ 2) := calc
    ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1)]
    _ ≤ Real.pi / 2 * ‖x‖ ^ 2 + 1 := by nlinarith
    _ ≤ _ := Real.add_one_le_exp _
  simp only [gaussian, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  calc
    _ ≤ Real.exp (Real.pi / 2 * ‖x‖ ^ 2) * Real.exp (-Real.pi * ‖x‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hexp (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

private theorem gaussian_norm_moment_integrable {n : ℕ} :
    Integrable (fun x : Euclidean n => ‖x‖ * ‖gaussian Real.pi x‖) := by
  refine (gaussian_integrable (n := n) (a := Real.pi / 2) (by positivity)).norm.mono'
    (by unfold gaussian; fun_prop) (Eventually.of_forall fun x => ?_)
  simpa only [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using gaussian_norm_moment_bound x

private theorem gaussian_fourier {n : ℕ} :
    𝓕 (gaussian (n := n) Real.pi) = gaussian Real.pi := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  funext x
  change 𝓕 (fun y : Euclidean n => (Real.exp (-Real.pi * ‖y‖ ^ 2) : ℂ)) x = _
  simpa [gaussian, Complex.ofReal_exp, hp, pow_two, mul_assoc, mul_left_comm, mul_comm,
    neg_div] using
    fourier_gaussian_innerProductSpace (b := (Real.pi : ℂ))
      (show 0 < (Real.pi : ℂ).re from Real.pi_pos) x

private noncomputable def baseMoment {n : ℕ} (j : Fin n) (x : Euclidean n) : ℂ :=
  2 * (x.ofLp j : ℂ) * gaussian Real.pi x

private theorem baseMoment_fourier {n : ℕ} (j : Fin n) (ξ : Euclidean n) :
    𝓕 (baseMoment j) ξ = -2 * Complex.I * (ξ.ofLp j : ℂ) * gaussian Real.pi ξ := by
  let e : Euclidean n := EuclideanSpace.single j 1
  have he (x : Euclidean n) : ⟪x, e⟫ = x.ofLp j := by
    simp [e, EuclideanSpace.inner_single_right]
  have hG := gaussian_integrable (n := n) Real.pi_pos
  have hm := gaussian_norm_moment_integrable (n := n)
  have hDint : Integrable
      (VectorFourier.fourierSMulRight (innerSL ℝ) (gaussian (n := n) Real.pi)) := by
    refine (hm.const_mul (2 * Real.pi * ‖innerSL ℝ (E := Euclidean n)‖)).mono'
      hG.aestronglyMeasurable.fourierSMulRight ?_
    exact Eventually.of_forall fun x => by
      simpa only [mul_assoc] using
        VectorFourier.norm_fourierSMulRight_le (innerSL ℝ) (gaussian Real.pi) x
  have hD := congrArg (fun L : Euclidean n →L[ℝ] ℂ => L e)
    (Real.hasFDerivAt_fourier hG hm ξ).fderiv
  change fderiv ℝ (𝓕 (gaussian Real.pi)) ξ e =
    𝓕 (VectorFourier.fourierSMulRight (innerSL ℝ) (gaussian Real.pi)) ξ e at hD
  rw [gaussian_fourier, Real.fourier_continuousLinearMap_apply hDint] at hD
  have hright :
      (fun x : Euclidean n => VectorFourier.fourierSMulRight (innerSL ℝ)
        (gaussian Real.pi) x e) = (-(Real.pi : ℂ) * Complex.I) • baseMoment j := by
    funext x
    simp only [VectorFourier.fourierSMulRight_apply, Pi.smul_apply,
      Complex.real_smul, smul_eq_mul, baseMoment]
    rw [show (innerSL ℝ x) e = x.ofLp j from he x]
    ring
  rw [hright] at hD
  change fderiv ℝ (gaussian Real.pi) ξ e =
    VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ (Euclidean n))
      ((-(Real.pi : ℂ) * Complex.I) • baseMoment j) ξ at hD
  rw [VectorFourier.fourierIntegral_const_smul] at hD
  change fderiv ℝ (gaussian Real.pi) ξ e =
    (-(Real.pi : ℂ) * Complex.I) * 𝓕 (baseMoment j) ξ at hD
  have hderiv : fderiv ℝ (gaussian Real.pi) ξ e =
      -2 * (Real.pi : ℂ) * (ξ.ofLp j : ℂ) * gaussian Real.pi ξ := by
    have hd := Complex.ofRealCLM.hasFDerivAt.comp ξ
      (((hasStrictFDerivAt_norm_sq ξ).hasFDerivAt.const_mul (-Real.pi)).exp)
    have hde := congrArg (fun L : Euclidean n →L[ℝ] ℂ => L e) hd.fderiv
    change fderiv ℝ (gaussian Real.pi) ξ e = _ at hde
    rw [hde]
    simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      smul_apply, smul_eq_mul, innerSL_apply_apply, he,
      Complex.ofReal_mul, Complex.ofReal_neg, gaussian]
    push_cast
    ring
  rw [hderiv] at hD
  apply mul_left_cancel₀ (show -(Real.pi : ℂ) * Complex.I ≠ 0 by
    exact mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
  rw [← hD]
  linear_combination
    -2 * (Real.pi : ℂ) * (ξ.ofLp j : ℂ) * gaussian Real.pi ξ * Complex.I_sq

private noncomputable def scaledMoment {n : ℕ} (j : Fin n) (r : ℝ) (x : Euclidean n) : ℂ :=
  ((r⁻¹ ^ (n + 1) : ℝ) : ℂ) * baseMoment j (r⁻¹ • x)

private theorem baseMoment_integrable {n : ℕ} (j : Fin n) : Integrable (baseMoment j) := by
  apply ((gaussian_norm_moment_integrable (n := n)).const_mul 2).mono'
  · unfold baseMoment gaussian
    fun_prop
  · refine Eventually.of_forall fun x => ?_
    simp only [baseMoment, norm_mul, Complex.norm_ofNat, Complex.norm_real, mul_assoc]
    gcongr
    exact PiLp.norm_apply_le x j

private theorem baseMoment_weighted_integrable {n : ℕ} (j : Fin n) :
    Integrable (fun x : Euclidean n => ‖x‖ * ‖baseMoment j x‖) := by
  refine ((gaussian_integrable (n := n) (a := Real.pi / 2) (by positivity)).norm.const_mul 2).mono'
    (by unfold baseMoment gaussian; fun_prop) (Eventually.of_forall fun x => ?_)
  have hhalf : 1 ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hexp : ‖x‖ ^ 2 ≤ Real.exp (Real.pi / 2 * ‖x‖ ^ 2) := by
    linarith [Real.add_one_le_exp (Real.pi / 2 * ‖x‖ ^ 2),
      mul_le_mul_of_nonneg_right hhalf (sq_nonneg ‖x‖)]
  simp only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc
    ‖x‖ * ‖baseMoment j x‖ ≤ 2 * (‖x‖ ^ 2 * Real.exp (-Real.pi * ‖x‖ ^ 2)) := by
      have hcoord : ‖x.ofLp j‖ ≤ ‖x‖ := PiLp.norm_apply_le x j
      simp only [baseMoment, gaussian, norm_mul, Complex.norm_two, Complex.norm_real,
        abs_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs]
      rw [Real.norm_eq_abs] at hcoord
      calc
        _ = 2 * (‖x‖ * |x.ofLp j| * Real.exp (-Real.pi * ‖x‖ ^ 2)) := by ring
        _ ≤ _ := by rw [pow_two]; gcongr
    _ ≤ 2 * (Real.exp (Real.pi / 2 * ‖x‖ ^ 2) * Real.exp (-Real.pi * ‖x‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp (Real.exp_nonneg _)) (by norm_num)
    _ = _ := by
      simp only [gaussian, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
      rw [← Real.exp_add]
      congr 2
      ring

private theorem scaledMoment_measurable {n : ℕ} (j : Fin n) :
    Measurable (fun p : ℝ × Euclidean n => scaledMoment j p.1 p.2) := by
  unfold scaledMoment baseMoment gaussian
  fun_prop

private theorem scaledMoment_integrable {n : ℕ} (j : Fin n) {r : ℝ} (hr : r ≠ 0) :
    Integrable (scaledMoment j r) :=
  ((baseMoment_integrable j).comp_smul (inv_ne_zero hr)).const_mul _

private theorem scaledMoment_integral_norm {n : ℕ} (j : Fin n) {r : ℝ} (hr : 0 < r) :
    ∫ x, ‖scaledMoment j r x‖ = r⁻¹ * ∫ x, ‖baseMoment j x‖ := by
  simp only [scaledMoment, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hr.le) _)]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun x : Euclidean n => ‖baseMoment j x‖) hr.le]
  simp only [finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [pow_succ', mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), mul_one]

private theorem scaledMoment_fourier {n : ℕ} (j : Fin n) {r : ℝ} (hr : 0 < r)
    (ξ : Euclidean n) :
    𝓕 (scaledMoment j r) ξ =
      -2 * Complex.I * (ξ.ofLp j : ℂ) * (Real.exp (-(Real.pi * ‖ξ‖ ^ 2) * r ^ 2) : ℂ) := by
  have hinner (x : Euclidean n) : ⟪r⁻¹ • x, r • ξ⟫ = ⟪x, ξ⟫ := by
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  calc
    𝓕 (scaledMoment j r) ξ = ((r⁻¹ ^ (n + 1) : ℝ) : ℂ) *
        (r ^ n : ℝ) * 𝓕 (baseMoment j) (r • ξ) := by
      rw [Real.fourier_eq', Real.fourier_eq']
      simp only [scaledMoment, smul_eq_mul]
      have hs := Measure.integral_comp_inv_smul_of_nonneg volume
        (fun x => Complex.exp ((↑(-2 * Real.pi * ⟪x, r • ξ⟫) * Complex.I)) *
          baseMoment j x) hr.le
      simp only [hinner, finrank_euclideanSpace_fin, Complex.real_smul] at hs
      rw [mul_assoc, ← hs, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with x
      ring
    _ = _ := by
      rw [baseMoment_fourier]
      have hs : ((r⁻¹ ^ (n + 1) : ℝ) : ℂ) * (r ^ n : ℝ) = (r⁻¹ : ℝ) := by
        norm_cast
        rw [pow_succ', mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), mul_one]
      rw [hs]
      have he : -Real.pi * ‖r • ξ‖ ^ 2 = -(Real.pi * ‖ξ‖ ^ 2) * r ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
        ring
      simp only [gaussian, he, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul,
        Complex.ofReal_inv]
      have hc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      field_simp

private def heatWindow (k : ℕ) : Set ℝ :=
  Icc ((k + 1 : ℝ)⁻¹) (k + 1 : ℝ)

private theorem heatWindow_pos (k : ℕ) : heatWindow k ⊆ Ioi (0 : ℝ) := by
  intro r hr
  exact lt_of_lt_of_le (by positivity) hr.1

private noncomputable def heatKernel {n : ℕ} (j : Fin n) (k : ℕ) (x : Euclidean n) : ℂ :=
  ∫ r in heatWindow k, scaledMoment j r x

private theorem scaledMoment_integrable_prod {n : ℕ} (j : Fin n) (k : ℕ) :
    Integrable (fun p : ℝ × Euclidean n => scaledMoment j p.1 p.2)
      ((volume.restrict (heatWindow k)).prod volume) := by
  refine (integrable_prod_iff (scaledMoment_measurable j).aestronglyMeasurable).2 ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (show MeasurableSet (heatWindow k) from measurableSet_Icc)] with r hr
    exact scaledMoment_integrable j (ne_of_gt (heatWindow_pos k hr))
  · have hinv : ContinuousOn (fun r : ℝ => r⁻¹) (heatWindow k) :=
      continuous_id.continuousOn.inv₀ (fun _ hr => ne_of_gt (heatWindow_pos k hr))
    have hc : ContinuousOn (fun r : ℝ => r⁻¹ * ∫ x, ‖baseMoment j x‖) (heatWindow k) :=
      hinv.mul continuousOn_const
    refine (hc.integrableOn_compact isCompact_Icc).congr ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (show MeasurableSet (heatWindow k) from measurableSet_Icc)] with r hr
    exact (scaledMoment_integral_norm j (heatWindow_pos k hr)).symm

private theorem heatKernel_fourier_eq {n : ℕ} (j : Fin n) (k : ℕ) (ξ : Euclidean n) :
    𝓕 (heatKernel j k) ξ = (-2 * Complex.I * (ξ.ofLp j : ℂ)) *
      Complex.ofReal (∫ r in heatWindow k, Real.exp (-(Real.pi * ‖ξ‖ ^ 2) * r ^ 2)) := by
  let phase (x : Euclidean n) := Complex.exp ((↑(-2 * Real.pi * ⟪x, ξ⟫) * Complex.I))
  have hphase : Continuous phase := by unfold phase; fun_prop
  have hphase_norm (x : Euclidean n) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hj : Integrable (fun p : Euclidean n × ℝ => phase p.1 * scaledMoment j p.2 p.1)
      ((volume : Measure (Euclidean n)).prod (volume.restrict (heatWindow k))) := by
    refine (scaledMoment_integrable_prod j k).swap.mono ?_ ?_
    · exact (hphase.measurable.comp measurable_fst |>.mul
        ((scaledMoment_measurable j).comp measurable_swap)).aestronglyMeasurable
    · exact Eventually.of_forall fun p => by
        rw [norm_mul, hphase_norm, one_mul]
        rfl
  calc
    𝓕 (heatKernel j k) ξ =
        ∫ x, ∫ r in heatWindow k, phase x * scaledMoment j r x := by
      simp only [Real.fourier_eq', smul_eq_mul, heatKernel, phase, integral_const_mul]
    _ = ∫ r in heatWindow k, 𝓕 (scaledMoment j r) ξ := by
      simpa only [Real.fourier_eq', smul_eq_mul, phase] using
        integral_integral_swap (f := fun x r => phase x * scaledMoment j r x) hj
    _ = _ := by
      rw [← integral_complex_ofReal, ← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Icc
      intro r hr
      exact scaledMoment_fourier j (heatWindow_pos k hr) ξ

private theorem heatWindow_monotone : Monotone heatWindow := by
  intro k l hkl r hr
  have hle : (k : ℝ) + 1 ≤ (l : ℝ) + 1 := by gcongr
  exact ⟨((inv_le_inv₀ (by positivity) (by positivity)).2 hle).trans hr.1, hr.2.trans hle⟩

private theorem iUnion_heatWindow : (⋃ k, heatWindow k) = Ioi (0 : ℝ) := by
  apply Subset.antisymm (iUnion_subset heatWindow_pos)
  intro r hr
  obtain ⟨k, hk⟩ := exists_nat_ge (max r r⁻¹)
  have hip : (r⁻¹ : ℝ) ≤ (k : ℝ) + 1 := by linarith [le_max_right r r⁻¹]
  have hrp : r ≤ (k : ℝ) + 1 := by linarith [le_max_left r r⁻¹]
  exact mem_iUnion.mpr ⟨k, (inv_le_comm₀ (by positivity) hr).2 hip, hrp⟩

private theorem gaussian_halfline {n : ℕ} {ξ : Euclidean n} (hξ : ξ ≠ 0) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-(Real.pi * ‖ξ‖ ^ 2) * r ^ 2) = ‖ξ‖⁻¹ / 2 := by
  have hnorm := norm_ne_zero_iff.mpr hξ
  rw [integral_gaussian_Ioi]
  rw [show Real.pi / (Real.pi * ‖ξ‖ ^ 2) = (‖ξ‖ ^ 2)⁻¹ by
    field_simp [Real.pi_ne_zero, hnorm], Real.sqrt_inv, Real.sqrt_sq (norm_nonneg _)]

private theorem heatKernel_fourier {n : ℕ} (j : Fin n) :
    (∀ k, Integrable (heatKernel j k)) ∧
    (∀ k ξ, ‖𝓕 (heatKernel j k) ξ‖ ≤ 1) ∧
    (∀ ξ, Tendsto (fun k => 𝓕 (heatKernel j k) ξ) atTop (𝓝 (symbol j ξ))) := by
  refine ⟨fun k => (scaledMoment_integrable_prod j k).integral_prod_right, ?_, ?_⟩
  · intro k ξ
    by_cases hξ : ξ = 0
    · simp [hξ, heatKernel_fourier_eq]
    let H (r : ℝ) := Real.exp (-(Real.pi * ‖ξ‖ ^ 2) * r ^ 2)
    have hH : Integrable H := integrable_exp_neg_mul_sq
      (mul_pos Real.pi_pos (pow_pos (norm_pos_iff.mpr hξ) _))
    have ha : 0 ≤ ∫ r in heatWindow k, H r :=
      setIntegral_nonneg measurableSet_Icc (fun _ _ => Real.exp_nonneg _)
    have hb : ∫ r in heatWindow k, H r ≤ ‖ξ‖⁻¹ / 2 := by
      rw [← gaussian_halfline hξ]
      exact setIntegral_mono_set hH.integrableOn (Eventually.of_forall fun _ => Real.exp_nonneg _)
        (Eventually.of_forall (heatWindow_pos k))
    calc
      ‖𝓕 (heatKernel j k) ξ‖ = 2 * ‖ξ.ofLp j‖ * ∫ r in heatWindow k, H r := by
        rw [heatKernel_fourier_eq]
        change ‖(-2 * Complex.I * (ξ.ofLp j : ℂ)) *
          Complex.ofReal (∫ r in heatWindow k, H r)‖ = _
        simp [Real.norm_eq_abs, abs_of_nonneg ha]
      _ ≤ 2 * ‖ξ‖ * (‖ξ‖⁻¹ / 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le ξ j) (by norm_num))
          hb ha (by positivity)
      _ = 1 := by field_simp [norm_ne_zero_iff.mpr hξ]
  · intro ξ
    by_cases hξ : ξ = 0
    · simp [hξ, heatKernel_fourier_eq, symbol]
    let H (r : ℝ) := Real.exp (-(Real.pi * ‖ξ‖ ^ 2) * r ^ 2)
    have hH : Integrable H := integrable_exp_neg_mul_sq
      (mul_pos Real.pi_pos (pow_pos (norm_pos_iff.mpr hξ) _))
    have hlim := tendsto_setIntegral_of_monotone
      (fun k => (show MeasurableSet (heatWindow k) from measurableSet_Icc))
      heatWindow_monotone (f := H) hH.integrableOn
    rw [iUnion_heatWindow] at hlim
    change Tendsto _ _ (𝓝 (∫ r in Ioi (0 : ℝ), Real.exp (-(Real.pi * ‖ξ‖ ^ 2) * r ^ 2))) at hlim
    rw [gaussian_halfline hξ] at hlim
    simp only [heatKernel_fourier_eq]
    have hc : (-2 * Complex.I * (ξ.ofLp j : ℂ)) * ((‖ξ‖⁻¹ / 2 : ℝ) : ℂ) = symbol j ξ := by
      unfold symbol
      push_cast
      ring
    rw [← hc]
    have hcast : Tendsto Complex.ofReal (𝓝 (‖ξ‖⁻¹ / 2)) (𝓝 (↑(‖ξ‖⁻¹ / 2) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt
    exact (hcast.comp hlim).const_mul _

private noncomputable def scaleProfile (n : ℕ) (b r : ℝ) : ℝ :=
  r⁻¹ ^ (n + 2) * Real.exp (-b * (r⁻¹) ^ 2)

private theorem scaledMoment_eq {n : ℕ} (j : Fin n) {r : ℝ} (hr : 0 < r)
    (x : Euclidean n) :
    scaledMoment j r x =
      2 * (x.ofLp j : ℂ) * (scaleProfile n (Real.pi * ‖x‖ ^ 2) r : ℂ) := by
  have he : -Real.pi * ‖r⁻¹ • x‖ ^ 2 = -(Real.pi * ‖x‖ ^ 2) * (r⁻¹) ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    ring
  simp only [scaledMoment, baseMoment, gaussian, he, PiLp.smul_apply, smul_eq_mul, scaleProfile]
  rw [pow_succ _ (n + 1)]
  push_cast
  ring

private theorem scaleProfile_pullback (n : ℕ) (b : ℝ) {r : ℝ} (hr : 0 < r) :
    (|(-1 : ℝ)| * r ^ ((-1 : ℝ) - 1)) •
      ((r ^ (-1 : ℝ)) ^ (n : ℝ) * Real.exp (-b * (r ^ (-1 : ℝ)) ^ (2 : ℝ))) =
    scaleProfile n b r := by
  simp only [Real.rpow_neg_one, Real.rpow_natCast, Real.rpow_two, abs_neg, abs_one,
    one_mul, smul_eq_mul, scaleProfile]
  rw [show (-1 : ℝ) - 1 = -2 by norm_num, Real.rpow_neg hr.le, Real.rpow_two, ← inv_pow,
    pow_add]
  ring

private theorem scaleProfile_integrableOn (n : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (scaleProfile n b) (Ioi (0 : ℝ)) := by
  have hq : (-1 : ℝ) < (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow hq (by norm_num : (0 : ℝ) < 2) hb
  refine ((integrableOn_Ioi_comp_rpow_iff _ (by norm_num : (-1 : ℝ) ≠ 0)).mpr h).congr_fun
    (fun _ hr => scaleProfile_pullback n b hr) measurableSet_Ioi

private theorem scaleProfile_integral (n : ℕ) {b : ℝ} (hb : 0 < b) :
    ∫ r in Ioi (0 : ℝ), scaleProfile n b r =
      b ^ (-((n : ℝ) + 1) / 2) * (1 / 2) * Real.Gamma (((n : ℝ) + 1) / 2) := by
  have hq : (-1 : ℝ) < (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [← integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0 : ℝ) < 2) hq hb,
    ← integral_comp_rpow_Ioi (fun u : ℝ => u ^ (n : ℝ) * Real.exp (-b * u ^ (2 : ℝ)))
      (by norm_num : (-1 : ℝ) ≠ 0)]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ hr => (scaleProfile_pullback n b hr).symm

private theorem scaledMoment_integrableOn_pos {n : ℕ} (j : Fin n) (x : Euclidean n) :
    IntegrableOn (fun r => scaledMoment j r x) (Ioi (0 : ℝ)) := by
  by_cases hx : x = 0
  · simp [hx, scaledMoment, baseMoment]
  have hp := scaleProfile_integrableOn n (mul_pos Real.pi_pos (pow_pos (norm_pos_iff.mpr hx) 2))
  have hmul : IntegrableOn (fun r => 2 * (x.ofLp j : ℂ) *
      (scaleProfile n (Real.pi * ‖x‖ ^ 2) r : ℂ)) (Ioi (0 : ℝ)) :=
    hp.ofReal.const_mul _
  exact hmul.congr_fun
    (fun _ hr => (scaledMoment_eq j hr x).symm) measurableSet_Ioi

private theorem scaledMoment_integral {n : ℕ} (j : Fin n) {x : Euclidean n} (hx : x ≠ 0) :
    ∫ r in Ioi (0 : ℝ), scaledMoment j r x =
      Complex.ofReal (dimensionalConstant n * (x.ofLp j / ‖x‖ ^ (n + 1))) := by
  have hp := mul_pos Real.pi_pos (pow_pos (norm_pos_iff.mpr hx) 2)
  calc
    _ = ∫ r in Ioi (0 : ℝ), 2 * (x.ofLp j : ℂ) *
        (scaleProfile n (Real.pi * ‖x‖ ^ 2) r : ℂ) :=
      setIntegral_congr_fun measurableSet_Ioi fun _ hr => scaledMoment_eq j hr x
    _ = _ := by
      rw [integral_const_mul, integral_complex_ofReal, scaleProfile_integral n hp]
      have hs : (Real.pi * ‖x‖ ^ 2) ^ (-((n : ℝ) + 1) / 2) =
          (Real.pi ^ (((n : ℝ) + 1) / 2))⁻¹ * (‖x‖ ^ (n + 1))⁻¹ := by
        rw [show -((n : ℝ) + 1) / 2 = -(((n : ℝ) + 1) / 2) by ring,
          Real.mul_rpow Real.pi_pos.le (sq_nonneg _), Real.rpow_neg Real.pi_pos.le,
          Real.rpow_neg (sq_nonneg _), ← Real.rpow_two ‖x‖, ← Real.rpow_mul (norm_nonneg _),
          show (2 : ℝ) * (((n : ℝ) + 1) / 2) = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
      rw [hs]
      unfold dimensionalConstant
      push_cast
      simp only [div_eq_mul_inv]
      ring

private noncomputable def lowerHeat {n : ℕ} (j : Fin n) (a : ℝ) (x : Euclidean n) : ℂ :=
  ∫ r in Ioi a, scaledMoment j r x

private noncomputable def comparisonKernel {n : ℕ} (j : Fin n) (x : Euclidean n) : ℂ :=
  lowerHeat j 1 x - (truncatedKernel j 1 x : ℂ)

private theorem comparisonKernel_outside {n : ℕ} (j : Fin n) {x : Euclidean n}
    (hx : 1 ≤ ‖x‖) :
    comparisonKernel j x = -∫ r in Ioc (0 : ℝ) 1, scaledMoment j r x := by
  have hx₀ : x ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (zero_lt_one.trans_le hx))
  unfold comparisonKernel lowerHeat
  rw [truncatedKernel, if_pos hx, ← scaledMoment_integral j hx₀, ← Ioi_sdiff_Ioi,
    setIntegral_sdiff measurableSet_Ioi (scaledMoment_integrableOn_pos j x)
      (Ioi_subset_Ioi zero_le_one)]
  ring

private theorem comparisonKernel_zero_integral {n : ℕ} (j : Fin n) :
    ∫ x, comparisonKernel j x = 0 := by
  have hodd (x : Euclidean n) : comparisonKernel j (-x) = -comparisonKernel j x := by
    have hm (r : ℝ) : scaledMoment j r (-x) = -scaledMoment j r x := by
      simp [scaledMoment, baseMoment, gaussian, PiLp.neg_apply, smul_neg]
    have ht : truncatedKernel j 1 (-x) = -truncatedKernel j 1 x := by
      simp only [truncatedKernel, norm_neg, PiLp.neg_apply, neg_div, mul_neg]
      split_ifs <;> simp
    simp only [comparisonKernel, lowerHeat, hm, integral_neg, ht, Complex.ofReal_neg]
    ring
  have he : (∫ x, comparisonKernel j x) = -∫ x, comparisonKernel j x := by
    calc
      _ = ∫ x, comparisonKernel j (-x) := (integral_neg_eq_self (comparisonKernel j) volume).symm
      _ = _ := by simp only [hodd, integral_neg]
  linear_combination (1 / 2 : ℂ) * he

private theorem lowerHeat_bound {n : ℕ} (j : Fin n) {b : ℝ} (hb : 0 < b) (x : Euclidean n) :
    ‖lowerHeat j b x‖ ≤ 2 * b⁻¹ ^ n / (n : ℝ) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have hq : (-((n + 1 : ℕ) : ℝ)) < -1 := by push_cast; linarith
  let H (r : ℝ) := r ^ (-((n + 1 : ℕ) : ℝ))
  have hH : IntegrableOn H (Ioi b) := integrableOn_Ioi_rpow_of_lt hq hb
  have hm (z : Euclidean n) : ‖baseMoment j z‖ ≤ 2 := by
    have hg : ‖gaussian (Real.pi / 2) z‖ ≤ 1 := by
      simp only [gaussian, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff, neg_mul]
      exact neg_nonpos.mpr (mul_nonneg (by positivity) (sq_nonneg _))
    calc
      ‖baseMoment j z‖ = 2 * (‖z.ofLp j‖ * ‖gaussian Real.pi z‖) := by
        simp [baseMoment, mul_assoc]
      _ ≤ 2 * (‖z‖ * ‖gaussian Real.pi z‖) := by
        gcongr
        exact PiLp.norm_apply_le z j
      _ ≤ 2 := by linarith [(gaussian_norm_moment_bound z).trans hg]
  calc
    ‖lowerHeat j b x‖ ≤ ∫ r in Ioi b, 2 * H r := by
      apply norm_integral_le_of_norm_le (hH.const_mul 2)
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := b))]
        with r hr
      have hrp := hb.trans hr
      simp only [scaledMoment, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hrp.le) _), H,
        Real.rpow_neg hrp.le, Real.rpow_natCast, ← inv_pow]
      rw [mul_comm 2]
      gcongr
      exact hm _
    _ = _ := by
      simp only [H, integral_const_mul, integral_Ioi_rpow_of_lt hq hb]
      rw [show -((n + 1 : ℕ) : ℝ) + 1 = -(n : ℝ) by push_cast; ring,
        Real.rpow_neg hb.le, Real.rpow_natCast, ← inv_pow]
      ring

private theorem scaledMoment_rescale {n : ℕ} (j : Fin n) (a r : ℝ) (x : Euclidean n) :
    scaledMoment j (a * r) x =
      ((a⁻¹ ^ (n + 1) : ℝ) : ℂ) * scaledMoment j r (a⁻¹ • x) := by
  simp only [scaledMoment, mul_inv_rev, mul_pow, mul_smul, Complex.ofReal_mul]
  ring

private theorem lowerHeat_rescale {n : ℕ} (j : Fin n) {a : ℝ} (ha : 0 < a) (x : Euclidean n) :
    lowerHeat j a x = ((a⁻¹ ^ n : ℝ) : ℂ) * lowerHeat j 1 (a⁻¹ • x) := by
  have hs := integral_comp_mul_left_Ioi' (fun r => scaledMoment j r x) 1 ha
  simp only [mul_one, scaledMoment_rescale, integral_const_mul, Complex.real_smul] at hs
  unfold lowerHeat
  rw [← hs, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]

private theorem truncatedKernel_rescale {n : ℕ} (j : Fin n) {a : ℝ} (ha : 0 < a)
    (x : Euclidean n) : truncatedKernel j a x = a⁻¹ ^ n * truncatedKernel j 1 (a⁻¹ • x) := by
  simp only [truncatedKernel, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha),
    PiLp.smul_apply, smul_eq_mul]
  simp only [show 1 ≤ a⁻¹ * ‖x‖ ↔ a ≤ ‖x‖ by
    rw [← div_eq_inv_mul, le_div_iff₀ ha, one_mul]]
  split_ifs with h
  · have hnorm : ‖x‖ ≠ 0 := ne_of_gt (ha.trans_le h)
    simp only [mul_pow, pow_succ _ n, inv_pow]
    field_simp
  · rw [mul_zero]

private theorem heatKernel_eq_lowerHeat_sub {n : ℕ} (j : Fin n) (k : ℕ) (x : Euclidean n) :
    heatKernel j k x = lowerHeat j ((k + 1 : ℝ)⁻¹) x - lowerHeat j (k + 1 : ℝ) x := by
  have h₁ : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hle := (inv_le_one_of_one_le₀ h₁).trans h₁
  rw [heatKernel, heatWindow, integral_Icc_eq_integral_Ioc, ← Ioi_sdiff_Ioi,
    setIntegral_sdiff measurableSet_Ioi
      ((scaledMoment_integrableOn_pos j x).mono_set (Ioi_subset_Ioi (by positivity)))
      (Ioi_subset_Ioi hle)]
  rfl

private theorem heatKernel_comparison {n : ℕ} (j : Fin n) (k : ℕ) (x : Euclidean n) :
    let b : ℝ := (k : ℝ) + 1
    let a : ℝ := b⁻¹
    heatKernel j k x = (truncatedKernel j a x : ℂ) +
      ((a⁻¹ ^ n : ℝ) : ℂ) * comparisonKernel j (a⁻¹ • x) - lowerHeat j b x := by
  dsimp only
  rw [heatKernel_eq_lowerHeat_sub, lowerHeat_rescale j (by positivity),
    truncatedKernel_rescale j (by positivity)]
  unfold comparisonKernel
  push_cast
  ring_nf

private theorem scaledMoment_weighted_integral {n : ℕ} (j : Fin n) {r : ℝ} (hr : 0 < r) :
    (∫ x, ‖x‖ * ‖scaledMoment j r x‖) = ∫ x, ‖x‖ * ‖baseMoment j x‖ := by
  calc
    _ = ∫ x, (r⁻¹ ^ n : ℝ) * (‖r⁻¹ • x‖ * ‖baseMoment j (r⁻¹ • x)‖) := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [scaledMoment, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_smul,
        abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hr.le) _), abs_of_pos (inv_pos.mpr hr),
        pow_succ]
      ring
    _ = _ := by
      rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
        (fun x : Euclidean n => ‖x‖ * ‖baseMoment j x‖) hr.le]
      simp only [finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc]
      rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]

private theorem weightedMoment_integrable_prod {n : ℕ} (j : Fin n) (R : ℝ) :
    Integrable (fun p : ℝ × Euclidean n => ‖p.2‖ * ‖scaledMoment j p.1 p.2‖)
      ((volume.restrict (Ioc 0 R)).prod volume) := by
  have hm : Measurable (fun p : ℝ × Euclidean n => ‖p.2‖ * ‖scaledMoment j p.1 p.2‖) :=
    measurable_snd.norm.mul (scaledMoment_measurable j).norm
  have hmem := ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Ioc (a := (0 : ℝ)) (b := R))
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · filter_upwards [hmem] with r hr
    have h := ((baseMoment_weighted_integrable j).comp_smul
      (inv_ne_zero (ne_of_gt hr.1))).const_mul (r⁻¹ ^ n)
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp only [scaledMoment, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hr.1.le) _), abs_of_pos (inv_pos.mpr hr.1),
      pow_succ]
    ring
  · refine (integrableOn_const (C := ∫ x, ‖x‖ * ‖baseMoment j x‖)
      (measure_Ioc_lt_top : volume (Ioc (0 : ℝ) R) < ∞).ne).congr ?_
    filter_upwards [hmem] with r hr
    simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      using (scaledMoment_weighted_integral j hr.1).symm

private theorem lowerHeat_stronglyMeasurable {n : ℕ} (j : Fin n) (a : ℝ) :
    StronglyMeasurable (lowerHeat j a) := by
  exact ((scaledMoment_measurable j).comp measurable_swap).stronglyMeasurable.integral_prod_right'

private theorem truncatedKernel_measurable {n : ℕ} (j : Fin n) (a : ℝ) :
    Measurable (truncatedKernel j a) := by
  unfold truncatedKernel
  exact Measurable.ite (measurableSet_le measurable_const continuous_norm.measurable)
    (by fun_prop) measurable_const

private theorem comparisonKernel_integrable {n : ℕ} (j : Fin n) :
    Integrable (comparisonKernel j) := by
  let s := {x : Euclidean n | ‖x‖ < 1}
  have hs : MeasurableSet s := measurableSet_lt continuous_norm.measurable measurable_const
  have hm : StronglyMeasurable (comparisonKernel j) :=
    (lowerHeat_stronglyMeasurable j 1).sub
      (Complex.continuous_ofReal.measurable.comp (truncatedKernel_measurable j 1)).stronglyMeasurable
  rw [← integrableOn_univ, ← union_compl_self s, integrableOn_union]
  constructor
  · have hfin : volume s < ⊤ := by
      change volume {x : Euclidean n | ‖x‖ < 1} < ⊤
      simp_rw [← mem_ball_zero_iff]
      exact measure_ball_lt_top
    refine (integrableOn_const (C := 2 / (n : ℝ)) hfin.ne).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hs] with x hx
    have hx' : ¬ 1 ≤ ‖x‖ := not_le.mpr hx
    simpa only [comparisonKernel, truncatedKernel, if_neg hx', Complex.ofReal_zero, sub_zero,
      inv_one, one_pow, mul_one] using lowerHeat_bound j zero_lt_one x
  · have hw := (weightedMoment_integrable_prod j 1).integral_prod_right
    refine hw.integrableOn.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hs.compl] with x hx
    have hx' : 1 ≤ ‖x‖ := le_of_not_gt hx
    rw [comparisonKernel_outside j hx', norm_neg]
    apply norm_integral_le_of_norm_le
    · exact ((scaledMoment_integrableOn_pos j x).mono_set fun r hr => hr.1).norm.const_mul _
    · exact Eventually.of_forall fun r => le_mul_of_one_le_left (norm_nonneg _) hx'

private theorem integral_translate_diff_le {n : ℕ} {f : Euclidean n → ℂ}
    (hf : Integrable f) (z : Euclidean n) :
    (∫ x, ‖f (x - z) - f x‖) ≤ 2 * ∫ x, ‖f x‖ := by
  calc
    _ ≤ ∫ x, ‖f (x - z)‖ + ‖f x‖ :=
      integral_mono ((hf.comp_sub_right z).sub hf).norm ((hf.comp_sub_right z).norm.add hf.norm)
        (fun _ => norm_sub_le _ _)
    _ = _ := by
      rw [integral_add (hf.comp_sub_right z).norm hf.norm,
        integral_sub_right_eq_self (fun x => ‖f x‖), two_mul]

private theorem tendsto_integral_translate_diff {n : ℕ} {f : Euclidean n → ℂ}
    (hf : Integrable f) :
    Tendsto (fun z : Euclidean n => ∫ x, ‖f (x - z) - f x‖) (𝓝 0) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨g, hgs, hfg, hgc, hgi⟩ :=
    hf.exists_hasCompactSupport_integral_sub_le (show 0 < ε / 4 by positivity)
  obtain ⟨R, hR⟩ := hgs.isBounded.subset_closedBall (0 : Euclidean n)
  obtain ⟨C, hC⟩ := hgs.exists_bound_of_continuousOn hgc.continuousOn
  have hCg (x : Euclidean n) : ‖g x‖ ≤ max C 0 := by
    by_cases hx : x ∈ tsupport g
    · exact (hC x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact le_max_right _ _
  let S := Metric.closedBall (0 : Euclidean n) (R + 1)
  have hglim : Tendsto (fun z : Euclidean n => ∫ x, ‖g (x - z) - g x‖) (𝓝 0) (𝓝 0) := by
    rw [← integral_zero (α := Euclidean n) (μ := volume) (G := ℝ)]
    refine tendsto_integral_filter_of_dominated_convergence
      (S.indicator fun _ => 2 * max C 0) (Eventually.of_forall fun z => by fun_prop)
      ?_ ?_ (Eventually.of_forall fun x => ?_)
    · filter_upwards [Metric.ball_mem_nhds (0 : Euclidean n) zero_lt_one] with z hz
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
        linarith [(norm_sub_le (g (x - z)) (g x)).trans (add_le_add (hCg _) (hCg _))]
      · rw [indicator_of_notMem hx]
        have hx' : R + 1 < ‖x‖ := by simpa only [S, mem_closedBall_zero_iff, not_le] using hx
        have hz' := mem_ball_zero_iff.mp hz
        have hx₁ : x ∉ tsupport g := fun h => by
          linarith [mem_closedBall_zero_iff.mp (hR h)]
        have hx₂ : x - z ∉ tsupport g := fun h => by
          have he : ‖x‖ ≤ ‖x - z‖ + ‖z‖ := by
            simpa only [sub_add_cancel] using norm_add_le (x - z) z
          linarith [mem_closedBall_zero_iff.mp (hR h)]
        simp [image_eq_zero_of_notMem_tsupport hx₁, image_eq_zero_of_notMem_tsupport hx₂]
    · rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
      exact integrableOn_const measure_closedBall_lt_top.ne
    · have ht := hgc.continuousAt.comp (continuousAt_const.sub continuousAt_id
          (f := fun _ : Euclidean n => x) (x := (0 : Euclidean n)))
      simpa using (ht.sub (continuousAt_const (y := g x))).norm.tendsto
  filter_upwards [Metric.tendsto_nhds.mp hglim (ε / 2) (by positivity)] with z hz
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at hz ⊢
  have hle : (∫ x, ‖f (x - z) - f x‖) ≤
      (∫ x, ‖f x - g x‖) + (∫ x, ‖g (x - z) - g x‖) + ∫ x, ‖f x - g x‖ := by
    have h₁ := ((hf.sub hgi).comp_sub_right z).norm
    have h₂ := ((hgi.comp_sub_right z).sub hgi).norm
    have h₃ := (hf.sub hgi).norm
    calc
      _ ≤ ∫ x, ‖f (x - z) - g (x - z)‖ + ‖g (x - z) - g x‖ + ‖f x - g x‖ := by
        apply integral_mono ((hf.comp_sub_right z).sub hf).norm ((h₁.add h₂).add h₃)
        intro x
        change ‖f (x - z) - f x‖ ≤ _
        simp only [Pi.add_apply, Pi.sub_apply]
        rw [norm_sub_rev (f x) (g x)]
        exact (norm_sub_le_norm_sub_add_norm_sub _ (g x) _).trans
          (add_le_add_left (norm_sub_le_norm_sub_add_norm_sub _ (g (x - z)) _) _)
      _ = _ := by
        simp only [Pi.sub_apply] at h₁ h₂ h₃
        rw [show (∫ x, ‖f (x - z) - g (x - z)‖ + ‖g (x - z) - g x‖ + ‖f x - g x‖) =
          ((∫ x, ‖f (x - z) - g (x - z)‖) + (∫ x, ‖g (x - z) - g x‖)) + ∫ x, ‖f x - g x‖
            from (integral_add (h₁.add h₂) h₃).trans (congrArg (· + _) (integral_add h₁ h₂)),
          integral_sub_right_eq_self (fun x => ‖f x - g x‖)]
  linarith

private noncomputable def rescaledKernel {n : ℕ} (q : Euclidean n → ℂ) (a : ℝ)
    (x : Euclidean n) : ℂ :=
  ((a⁻¹ ^ n : ℝ) : ℂ) * q (a⁻¹ • x)

private theorem rescaledKernel_integrable {n : ℕ} {q : Euclidean n → ℂ} (hq : Integrable q)
    {a : ℝ} (ha : a ≠ 0) : Integrable (rescaledKernel q a) :=
  (hq.comp_smul (inv_ne_zero ha)).const_mul _

private theorem rescaledKernel_conv_eq {n : ℕ} (q f : Euclidean n → ℂ)
    {a : ℝ} (ha : 0 < a) (x : Euclidean n) :
    (rescaledKernel q a ⋆[ContinuousLinearMap.mul ℂ ℂ] f) x =
      ∫ z, q z * f (x - a • z) := by
  have he := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun z => q z * f (x - a • z)) ha.le
  simp only [smul_smul, mul_inv_cancel₀ ha.ne', one_smul,
    finrank_euclideanSpace_fin, Complex.real_smul] at he
  rw [convolution_mul]
  unfold rescaledKernel
  simp_rw [mul_assoc]
  rw [integral_const_mul, he, ← mul_assoc, ← Complex.ofReal_mul,
    inv_pow, inv_mul_cancel₀ (pow_ne_zero _ ha.ne'), Complex.ofReal_one, one_mul]

private theorem rescaledKernel_conv_tendsto {n : ℕ} {q f : Euclidean n → ℂ}
    (hq : Integrable q) (hq₀ : ∫ x, q x = 0) (hf : Integrable f)
    {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (halim : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, ‖(rescaledKernel q (a k) ⋆[ContinuousLinearMap.mul ℂ ℂ] f) x‖)
      atTop (𝓝 0) := by
  let fₘ := hf.aestronglyMeasurable.mk f
  have hfm : StronglyMeasurable fₘ := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hfi : Integrable fₘ := hf.congr hf.aestronglyMeasurable.ae_eq_mk
  have heq (k : ℕ) : (rescaledKernel q (a k) ⋆[ContinuousLinearMap.mul ℂ ℂ] f) =
      rescaledKernel q (a k) ⋆[ContinuousLinearMap.mul ℂ ℂ] fₘ :=
    convolution_congr _ (EventuallyEq.rfl) hf.aestronglyMeasurable.ae_eq_mk
  simp only [heq]
  let A (k : ℕ) (p : Euclidean n × Euclidean n) := q p.1 * fₘ (p.2 - a k • p.1)
  let B (p : Euclidean n × Euclidean n) := q p.1 * fₘ p.2
  have hA (k : ℕ) : Integrable (A k) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (A k) (volume.prod volume) := by
      have hmap : Measurable (fun p : Euclidean n × Euclidean n => p.2 - a k • p.1) := by fun_prop
      exact (hq.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume))).mul
        (hfm.measurable.comp hmap).aestronglyMeasurable
    refine (integrable_prod_iff hmeas).mpr ⟨Eventually.of_forall fun z =>
      (hfi.comp_sub_right (a k • z)).const_mul (q z), ?_⟩
    simpa only [A, norm_mul, integral_const_mul, integral_sub_right_eq_self (fun x => ‖fₘ x‖)]
      using hq.norm.mul_const (∫ x, ‖fₘ x‖)
  have hB : Integrable B (volume.prod volume) := hq.mul_prod hfi
  have hAB (k : ℕ) : Integrable (A k - B) (volume.prod volume) := (hA k).sub hB
  let D (k : ℕ) (z : Euclidean n) := ‖q z‖ * ∫ x, ‖fₘ (x - a k • z) - fₘ x‖
  have hD (k : ℕ) : Integrable (D k) := by
    simpa only [D, A, B, Pi.sub_apply, ← mul_sub, norm_mul, integral_const_mul]
      using (hAB k).norm.integral_prod_left
  have hle (k : ℕ) :
      (∫ x, ‖(rescaledKernel q (a k) ⋆[ContinuousLinearMap.mul ℂ ℂ] fₘ) x‖) ≤ ∫ z, D k z := by
    have hswap := integral_integral_swap (f := fun z x => ‖(A k - B) (z, x)‖) (hAB k).norm
    rw [show (∫ z, D k z) = ∫ z, ∫ x, ‖(A k - B) (z, x)‖ from by
      simp only [D, A, B, Pi.sub_apply, ← mul_sub, norm_mul, integral_const_mul], hswap]
    apply integral_mono_ae
      (((rescaledKernel_integrable hq (ha k).ne').integrable_convolution
        (ContinuousLinearMap.mul ℂ ℂ) hfi).norm) ((hAB k).norm.integral_prod_right)
    filter_upwards [(hA k).prod_left_ae, hB.prod_left_ae] with x hAx hBx
    change Integrable (fun z => q z * fₘ (x - a k • z)) at hAx
    change Integrable (fun z => q z * fₘ x) at hBx
    rw [rescaledKernel_conv_eq q fₘ (ha k)]
    have hzero : ∫ z, q z * fₘ x = 0 := by rw [integral_mul_const, hq₀, zero_mul]
    have hsub : (∫ z, q z * fₘ (x - a k • z)) =
        ∫ z, q z * fₘ (x - a k • z) - q z * fₘ x := by
      rw [integral_sub hAx hBx, hzero, sub_zero]
    rw [hsub]
    simpa only [A, B, Pi.sub_apply, ← mul_sub, norm_mul, integral_const_mul]
      using norm_integral_le_integral_norm (fun z => q z * fₘ (x - a k • z) - q z * fₘ x)
  have hlim : Tendsto (fun k => ∫ z, D k z) atTop (𝓝 0) := by
    rw [← integral_zero (α := Euclidean n) (μ := volume) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence
      (fun z => ‖q z‖ * (2 * ∫ x, ‖fₘ x‖)) (fun k => (hD k).aestronglyMeasurable)
      (hq.norm.mul_const _) (fun k => Eventually.of_forall fun z => ?_)
      (Eventually.of_forall fun z => ?_)
    · rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _))]
      exact mul_le_mul_of_nonneg_left (integral_translate_diff_le hfi _) (norm_nonneg _)
    · have hz : Tendsto (fun k => a k • z) atTop (𝓝 (0 : Euclidean n)) := by
        simpa only [zero_smul] using halim.smul_const z
      simpa only [D, Function.comp_def, mul_zero] using
        ((tendsto_integral_translate_diff hfi).comp hz).const_mul ‖q z‖
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => integral_nonneg fun _ => norm_nonneg _) hle

private theorem boundedKernel_mul_integrable {n : ℕ} {K f : Euclidean n → ℂ} {C : ℝ}
    (hK : AEStronglyMeasurable K volume) (hC : ∀ z, ‖K z‖ ≤ C) (hf : Integrable f)
    (x : Euclidean n) : Integrable (fun z => K z * f (x - z)) := by
  refine ((hf.comp_sub_left x).norm.const_mul C).mono'
    (hK.convolution_integrand_snd (ContinuousLinearMap.mul ℂ ℂ) hf.aestronglyMeasurable x)
    (Eventually.of_forall fun z => ?_)
  simp only [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC z) (norm_nonneg _)

private theorem boundedKernel_conv_bound {n : ℕ} {K f : Euclidean n → ℂ} {C : ℝ}
    (hC : ∀ z, ‖K z‖ ≤ C) (hf : Integrable f) (x : Euclidean n) :
    ‖(K ⋆[ContinuousLinearMap.mul ℂ ℂ] f) x‖ ≤ C * ∫ z, ‖f z‖ := by
  rw [convolution_mul, ← integral_sub_left_eq_self (fun z => ‖f z‖) volume x, ← integral_const_mul]
  exact norm_integral_le_of_norm_le ((hf.comp_sub_left x).norm.const_mul C)
    (Eventually.of_forall fun z => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC z) (norm_nonneg _))

private theorem truncatedKernel_bound {n : ℕ} (j : Fin n) {a : ℝ} (ha : 0 < a)
    (z : Euclidean n) : ‖(truncatedKernel j a z : ℂ)‖ ≤ ‖dimensionalConstant n‖ / a ^ n := by
  rw [Complex.norm_real, truncatedKernel]
  split_ifs with hz
  · have hz₀ : 0 < ‖z‖ := ha.trans_le hz
    rw [norm_mul, norm_div, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    calc
      _ ≤ ‖dimensionalConstant n‖ * (‖z‖ / ‖z‖ ^ (n + 1)) := by
        gcongr
        exact PiLp.norm_apply_le z j
      _ = ‖dimensionalConstant n‖ / ‖z‖ ^ n := by
        rw [div_eq_mul_one_div]
        congr 1
        rw [pow_succ']
        field_simp
      _ ≤ _ := by gcongr
  · simp only [norm_zero]
    positivity

private theorem heatKernel_convolution_comparison {n : ℕ} (j : Fin n) (k : ℕ)
    {f : Euclidean n → ℂ} (hf : Integrable f) :
    let b : ℝ := (k : ℝ) + 1
    let a : ℝ := b⁻¹
    (heatKernel j k ⋆[ContinuousLinearMap.mul ℂ ℂ] f) =ᵐ[volume]
      fun x => truncatedRiesz j a f x +
        (rescaledKernel (comparisonKernel j) a ⋆[ContinuousLinearMap.mul ℂ ℂ] f) x -
        (lowerHeat j b ⋆[ContinuousLinearMap.mul ℂ ℂ] f) x := by
  dsimp only
  let b : ℝ := (k : ℝ) + 1
  let a : ℝ := b⁻¹
  have hb : 0 < b := by dsimp [b]; positivity
  have ha : 0 < a := inv_pos.mpr hb
  have ht (x : Euclidean n) : Integrable
      (fun z => (truncatedKernel j a z : ℂ) * f (x - z)) :=
    boundedKernel_mul_integrable ((Complex.continuous_ofReal.measurable.comp
      (truncatedKernel_measurable j a)).aestronglyMeasurable) (truncatedKernel_bound j ha) hf x
  have hl (x : Euclidean n) : Integrable (fun z => lowerHeat j b z * f (x - z)) :=
    boundedKernel_mul_integrable (lowerHeat_stronglyMeasurable j b).aestronglyMeasurable
      (lowerHeat_bound j hb) hf x
  have hc := (rescaledKernel_integrable (comparisonKernel_integrable j) ha.ne').ae_convolution_exists (ContinuousLinearMap.mul ℂ ℂ) hf
  filter_upwards [hc] with x hx
  change Integrable (fun z => rescaledKernel (comparisonKernel j) a z * f (x - z)) at hx
  simp only [truncatedRiesz, convolution_lsmul, Complex.real_smul, convolution_mul]
  calc
    _ = ∫ z, ((truncatedKernel j a z : ℂ) * f (x - z) +
        rescaledKernel (comparisonKernel j) a z * f (x - z)) - lowerHeat j b z * f (x - z) := by
      apply integral_congr_ae
      refine Eventually.of_forall fun z => ?_
      change heatKernel j k z * f (x - z) = _
      rw [heatKernel_comparison]
      unfold rescaledKernel
      change (((truncatedKernel j a z : ℂ) + _ - _) * _) = _
      ring
    _ = _ := (integral_sub ((ht x).add hx) (hl x)).trans
      (congrArg (· - _) (integral_add (ht x) hx))

private theorem heatKernel_tendstoInMeasure {n : ℕ} {j : Fin n} {f g : Euclidean n → ℂ}
    (hf : Integrable f) (hr : IsRieszTransform j f g) :
    TendstoInMeasure volume (fun k => heatKernel j k ⋆[ContinuousLinearMap.mul ℂ ℂ] f) atTop g := by
  let a (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹
  have ha (k : ℕ) : 0 < a k := by dsimp [a]; positivity
  have halim : Tendsto a atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have ha' : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨halim, Eventually.of_forall ha⟩
  let c (k : ℕ) := rescaledKernel (comparisonKernel j) (a k) ⋆[ContinuousLinearMap.mul ℂ ℂ] f
  have hc (k : ℕ) : Integrable (c k) :=
    (rescaledKernel_integrable (comparisonKernel_integrable j) (ha k).ne').integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hf
  have hclim : TendstoInMeasure volume c atTop 0 := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) (by simp)
      (fun k => (hc k).aestronglyMeasurable) aestronglyMeasurable_zero
    simp only [sub_zero, eLpNorm_one_eq_lintegral_enorm,
      ← ofReal_integral_norm_eq_lintegral_enorm (hc _)]
    have hlim := rescaledKernel_conv_tendsto (comparisonKernel_integrable j)
      (comparisonKernel_zero_integral j) hf ha halim
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hlim
  rw [tendstoInMeasure_iff_dist] at hclim ⊢
  have hs := (sharp_tendstoInMeasure hr).comp ha'
  rw [tendstoInMeasure_iff_dist] at hs
  intro δ hδ
  have hδ' : 0 < δ / 3 := by positivity
  have h₁ := hs (δ / 3) hδ'
  have h₂ := hclim (δ / 3) hδ'
  have ht : Tendsto (fun k => 2 * (a k) ^ n / (n : ℝ) * ∫ x, ‖f x‖) atTop (𝓝 0) := by
    simpa [zero_pow (Nat.ne_zero_of_lt j.isLt)] using
      (((halim.pow n).const_mul 2).div_const (n : ℝ)).mul_const (∫ x, ‖f x‖)
  have ht' := ht.eventually_lt_const hδ'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using h₁.add h₂) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [ht'] with k hk
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [heatKernel_convolution_comparison j k hf] with x hx hxδ
  change δ ≤ dist _ _ at hxδ
  by_contra! hnot
  have hnone : dist (truncatedRiesz j (a k) f x) (g x) < δ / 3 ∧ ‖c k x‖ < δ / 3 := by
    have hu : x ∉ ({y | δ / 3 ≤ dist (truncatedRiesz j (a k) f y) (g y)} ∪
        {y | δ / 3 ≤ dist (c k y) ((0 : Euclidean n → ℂ) y)}) := hnot
    simpa only [mem_union, mem_ofPred_eq, Pi.zero_apply, dist_zero_right, not_or, not_le] using hu
  have htail := (boundedKernel_conv_bound
    (lowerHeat_bound j (show 0 < (k : ℝ) + 1 by positivity)) hf x).trans_lt hk
  rw [hx, dist_eq_norm] at hxδ
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (truncatedRiesz j (a k) f x + c k x -
      (lowerHeat j ((k : ℝ) + 1) ⋆[ContinuousLinearMap.mul ℂ ℂ] f) x)
    (truncatedRiesz j (a k) f x) (g x)
  rw [show truncatedRiesz j (a k) f x + c k x -
      (lowerHeat j ((k : ℝ) + 1) ⋆[ContinuousLinearMap.mul ℂ ℂ] f) x -
      truncatedRiesz j (a k) f x =
      c k x - (lowerHeat j ((k : ℝ) + 1) ⋆[ContinuousLinearMap.mul ℂ ℂ] f) x by abel] at htri
  rw [dist_eq_norm] at hnone
  have hbound := norm_sub_le (c k x)
    ((lowerHeat j ((k : ℝ) + 1) ⋆[ContinuousLinearMap.mul ℂ ℂ] f) x)
  change δ ≤ ‖truncatedRiesz j (a k) f x + c k x -
    (lowerHeat j ((k : ℝ) + 1) ⋆[ContinuousLinearMap.mul ℂ ℂ] f) x - g x‖ at hxδ
  linarith [hnone.1, hnone.2]

private theorem fourier_pair {n : ℕ} {u : Euclidean n → ℂ} (hu : Integrable u)
    (φ : SchwartzMap (Euclidean n) ℂ) :
    (∫ ξ, 𝓕 u ξ * φ ξ) = ∫ x, u x * (𝓕 φ) x := by
  rw [SchwartzMap.fourier_coe]
  change (∫ ξ, VectorFourier.fourierIntegral Real.fourierChar volume
    (innerₗ (Euclidean n)) u ξ * φ ξ) =
    ∫ x, u x * VectorFourier.fourierIntegral Real.fourierChar volume
      (innerₗ (Euclidean n)) (φ : Euclidean n → ℂ) x
  have hp := VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ (Euclidean n)) (μ := volume) (ν := volume)
    Real.continuous_fourierChar continuous_inner hu (φ.integrable (μ := volume))
  rwa [flip_innerₗ] at hp

private theorem heatKernel_pair_bound {n : ℕ} (j : Fin n) (k : ℕ) {f : Euclidean n → ℂ}
    (hf : Integrable f) (φ : SchwartzMap (Euclidean n) ℂ) :
    ‖∫ x, (heatKernel j k ⋆[ContinuousLinearMap.mul ℂ ℂ] f) x * φ x‖ ≤
      (∫ x, ‖f x‖) * ∫ y, ‖(𝓕⁻ φ) y‖ := by
  obtain ⟨hK, hKbound, _⟩ := heatKernel_fourier j
  have hu := (hK k).integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hf
  rw [← integral_const_mul]
  have hp := fourier_pair hu (𝓕⁻ φ)
  rw [FourierTransform.fourier_fourierInv_eq] at hp
  rw [← hp]
  refine norm_integral_le_of_norm_le
    (((𝓕⁻ φ).integrable (μ := volume)).norm.const_mul _) (Eventually.of_forall fun y => ?_)
  rw [Real.fourier_mul_convolution_eq (hK k) hf, norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right
    (one_mul (∫ x, ‖f x‖) ▸
      mul_le_mul (hKbound k y)
        (show ‖𝓕 f y‖ ≤ ∫ x, ‖f x‖ from
          VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _)
        (norm_nonneg _) zero_le_one)
    (norm_nonneg _)

private theorem fourier_toLp_ae {n : ℕ} {u : Euclidean n → ℂ} (hu : Integrable u)
    (hu₂ : MemLp u 2 volume) :
    ((𝓕 (hu₂.toLp u) : Lp ℂ 2 (volume : Measure (Euclidean n))) : Euclidean n → ℂ)
      =ᵐ[volume] 𝓕 u := by
  have hc : Continuous (𝓕 u) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hu
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num)) hc.locallyIntegrable
  intro v hv hvc
  have ht : HasCompactSupport (Complex.ofRealCLM ∘ v) := hvc.comp_left rfl
  let φ := ht.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hv)
  have he := congrArg (fun F : TemperedDistribution (Euclidean n) ℂ => F φ)
    (Lp.fourier_toTemperedDistribution_eq (hu₂.toLp u))
  change (𝓕 (Lp.toTemperedDistribution (hu₂.toLp u))) φ =
    (Lp.toTemperedDistribution (𝓕 (hu₂.toLp u))) φ at he
  rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply] at he
  have hi : (∫ x, (𝓕 φ) x • (hu₂.toLp u) x) = ∫ x, u x * (𝓕 φ) x := by
    apply integral_congr_ae
    filter_upwards [hu₂.coeFn_toLp] with x hx
    rw [hx, smul_eq_mul, mul_comm]
  rw [hi, ← fourier_pair hu φ] at he
  simpa [φ, Complex.real_smul, smul_eq_mul, mul_comm] using he.symm

private theorem memLp_two_of_integrable_bounded {n : ℕ} {u : Euclidean n → ℂ} {C : ℝ}
    (hu : Integrable u) (hC : ∀ x, ‖u x‖ ≤ C) : MemLp u 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mpr
  apply (hu.norm.const_mul C).mono' (by fun_prop)
  exact Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (sq_nonneg _), pow_two]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

private theorem heatKernel_convolution_memLp_two {n : ℕ} (j : Fin n) (k : ℕ)
    {f : Euclidean n → ℂ} (hf : Integrable f) :
    MemLp (heatKernel j k ⋆[ContinuousLinearMap.mul ℂ ℂ] f) 2 volume := by
  let b : ℝ := k + 1
  have hb : 0 < b := by dsimp [b]; positivity
  have ha : 0 < b⁻¹ := inv_pos.mpr hb
  have hB (z : Euclidean n) : ‖heatKernel j k z‖ ≤
      2 * b⁻¹⁻¹ ^ n / (n : ℝ) + 2 * b⁻¹ ^ n / (n : ℝ) := by
    rw [heatKernel_eq_lowerHeat_sub]
    exact (norm_sub_le _ _).trans (add_le_add (lowerHeat_bound j ha z) (lowerHeat_bound j hb z))
  exact memLp_two_of_integrable_bounded
    ((heatKernel_fourier j).1 k |>.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hf)
    (boundedKernel_conv_bound hB hf)

private theorem heatKernel_L2_bound {n : ℕ} (j : Fin n) (k : ℕ) {f : Euclidean n → ℂ}
    (hf : Integrable f) (hf₂ : MemLp f 2 volume)
    (hu₂ : MemLp (heatKernel j k ⋆[ContinuousLinearMap.mul ℂ ℂ] f) 2 volume) :
    ‖hu₂.toLp _‖ ≤ ‖hf₂.toLp f‖ := by
  obtain ⟨hK, hKbound, _⟩ := heatKernel_fourier j
  have hu := (hK k).integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hf
  rw [← Lp.norm_fourier_eq (hu₂.toLp _), ← Lp.norm_fourier_eq (hf₂.toLp _),
    Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_ae ?_)
  filter_upwards [fourier_toLp_ae hu hu₂, fourier_toLp_ae hf hf₂] with ξ h₁ h₂
  rw [h₁, h₂, Real.fourier_mul_convolution_eq (hK k) hf, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hKbound k ξ)

private theorem badBall_cover {n : ℕ} (hn : 0 < n) {w : Euclidean n → ℝ}
    (hw : Integrable w) (hw₀ : ∀ x, 0 ≤ w x) {L : ℝ} (hL : 0 < L) :
    ∃ u : Set (Euclidean n × ℝ),
      u.Countable ∧
      (u.PairwiseDisjoint fun b => Metric.closedBall b.1 b.2) ∧
      (∀ b ∈ u, 0 < b.2 ∧
        L * volume.real (Metric.closedBall b.1 b.2) < ∫ y in Metric.closedBall b.1 b.2, w y) ∧
      (∀ b ∈ u, ∫ y in Metric.closedBall b.1 (4 * b.2), w y ≤
        L * volume.real (Metric.closedBall b.1 (4 * b.2))) ∧
      ∀ᵐ x ∂volume, L < w x → ∃ b ∈ u, x ∈ Metric.closedBall b.1 (4 * b.2) := by
  let B (x : Euclidean n) (r : ℝ) := Metric.closedBall x r
  let m : ℝ := volume.real (B 0 1)
  have hm : 0 < m := ENNReal.toReal_pos
    (Metric.measure_closedBall_pos volume (0 : Euclidean n) zero_lt_one).ne'
    measure_closedBall_lt_top.ne
  have hvol (x : Euclidean n) {r : ℝ} (hr : 0 ≤ r) :
      volume.real (B x r) = r ^ n * m := by
    simpa only [B, m, finrank_euclideanSpace_fin] using Measure.addHaar_real_closedBall' volume x hr
  let R := 1 + (∫ y, w y) / (L * m)
  have hR : 1 ≤ R := by
    have hi : 0 ≤ ∫ y, w y := integral_nonneg hw₀
    dsimp only [R]
    exact le_add_of_nonneg_right (div_nonneg hi (mul_nonneg hL.le hm.le))
  let S (x : Euclidean n) := {r : ℝ | 0 < r ∧ L * volume.real (B x r) < ∫ y in B x r, w y}
  have hBd (x : Euclidean n) : ∀ r ∈ S x, r ≤ R := by
    intro r hr
    by_contra! h
    have hr₁ := hR.trans h.le
    have hrn : r ≤ r ^ n := by
      simpa only [pow_one] using (pow_le_pow_right₀ hr₁ (Nat.one_le_iff_ne_zero.mpr hn.ne'))
    have hwle : (∫ y in B x r, w y) ≤ ∫ y, w y :=
      (setIntegral_mono_set (t := univ) hw.integrableOn (Eventually.of_forall hw₀)
        (Eventually.of_forall (subset_univ _))).trans_eq setIntegral_univ
    have hsmall : L * volume.real (B x r) < ∫ y, w y := hr.2.trans_le hwle
    rw [hvol x hr.1.le] at hsmall
    have hdiv : r < (∫ y, w y) / (L * m) := by
      apply (lt_div_iff₀ (mul_pos hL hm)).mpr
      calc
        r * (L * m) ≤ r ^ n * (L * m) := mul_le_mul_of_nonneg_right hrn (mul_nonneg hL.le hm.le)
        _ = L * (r ^ n * m) := by ring
        _ < _ := hsmall
    dsimp only [R] at h
    linarith
  let t := {b : Euclidean n × ℝ | b.2 ∈ S b.1 ∧ ∀ s ≥ 2 * b.2, s ∉ S b.1}
  have hsel (x : Euclidean n) (hS : (S x).Nonempty) :
      ∃ r, (x, r) ∈ t := by
    have hB : BddAbove (S x) := ⟨R, hBd x⟩
    obtain ⟨r₀, hr₀⟩ := hS
    have hsup := hr₀.1.trans_le (le_csSup hB hr₀)
    obtain ⟨r, hr, hr'⟩ := exists_lt_of_lt_csSup ⟨r₀, hr₀⟩
      (show sSup (S x) / 2 < sSup (S x) by linarith)
    exact ⟨r, hr, fun s hs hs' => (not_lt_of_ge (le_csSup hB hs')) (by linarith)⟩
  obtain ⟨u, hut, hdis, hcover⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    t Prod.fst Prod.snd R (fun b hb => hBd b.1 b.2 hb.1) 4 (by norm_num)
  refine ⟨u, hdis.countable_of_nonempty_interior ?_, hdis,
    fun b hb => (hut hb).1, ?_, ?_⟩
  · intro b hb
    exact ⟨b.1, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
      (Metric.mem_ball_self (hut hb).1.1)⟩
  · intro b hb
    by_contra! h
    have hr := (hut hb).1.1
    exact (hut hb).2 _ (by linarith) ⟨by positivity, h⟩
  · filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average
      (μ := volume) hw.locallyIntegrable 1] with x hx hxw
    have hlim := hx (ι := ℝ) (l := 𝓝[>] (0 : ℝ)) (fun _ => x) id tendsto_id
      (by
        filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
        simpa only [id_eq, one_mul] using Metric.mem_closedBall_self hr.le)
    have he := hlim.eventually_const_lt hxw
    have he' : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ S x := by
      filter_upwards [he, self_mem_nhdsWithin] with r hr (hr₀ : 0 < r)
      rw [id_eq, setAverage_eq, smul_eq_mul, ← div_eq_inv_mul] at hr
      have hpos : 0 < (volume : Measure (Euclidean n)).real (Metric.closedBall x r) :=
        ENNReal.toReal_pos (Metric.measure_closedBall_pos volume x hr₀).ne'
          measure_closedBall_lt_top.ne
      exact ⟨hr₀, (lt_div_iff₀ hpos).mp hr⟩
    obtain ⟨r, hr⟩ := hsel x he'.exists
    obtain ⟨b, hb, hsub⟩ := hcover (x, r) hr
    exact ⟨b, hb, hsub (Metric.mem_closedBall_self hr.1.1.le)⟩

private theorem badBall_enlarged_measure {n : ℕ} {ι : Type*} [Countable ι]
    {w : Euclidean n → ℝ} (hw : Integrable w) (hw₀ : ∀ x, 0 ≤ w x)
    (x : ι → Euclidean n) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    {L : ℝ} (hL : 0 < L)
    (hdis : Pairwise (Disjoint on fun i => Metric.closedBall (x i) (r i)))
    (hbad : ∀ i, L * volume.real (Metric.closedBall (x i) (r i)) ≤
      ∫ y in Metric.closedBall (x i) (r i), w y)
    {c : ℝ} (hc : 0 ≤ c) :
    volume (⋃ i, Metric.closedBall (x i) (c * r i)) ≤
      ENNReal.ofReal (c ^ n / L * ∫ y, w y) := by
  let B i := Metric.closedBall (x i) (r i)
  let E i := Metric.closedBall (x i) (c * r i)
  let a : ℝ := c ^ n / L
  have ha : 0 ≤ a := div_nonneg (pow_nonneg hc _) hL.le
  have hvol (i : ι) : volume.real (E i) = c ^ n * volume.real (B i) := by
    change volume.real (Metric.closedBall (x i) (c * r i)) =
      c ^ n * volume.real (Metric.closedBall (x i) (r i))
    rw [Measure.addHaar_real_closedBall' volume _ (mul_nonneg hc (hr i).le),
      Measure.addHaar_real_closedBall' volume _ (hr i).le, finrank_euclideanSpace_fin, mul_pow,
      mul_assoc]
  have hb (i : ι) : volume (E i) ≤ ENNReal.ofReal a *
      ∫⁻ y in B i, ENNReal.ofReal (w y) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hw.integrableOn (Eventually.of_forall hw₀),
      ← ENNReal.ofReal_mul ha,
      ← ENNReal.ofReal_toReal (a := volume (E i)) measure_closedBall_lt_top.ne]
    change ENNReal.ofReal (volume.real (E i)) ≤ _
    rw [hvol]
    apply ENNReal.ofReal_le_ofReal
    have h := mul_le_mul_of_nonneg_left (hbad i) ha
    change a * (L * volume.real (B i)) ≤ a * ∫ y in B i, w y at h
    rw [← mul_assoc, div_mul_cancel₀ _ hL.ne'] at h
    exact h
  calc
    volume (⋃ i, E i) ≤ ∑' i, volume (E i) := measure_iUnion_le _
    _ ≤ ∑' i, ENNReal.ofReal a * ∫⁻ y in B i, ENNReal.ofReal (w y) := ENNReal.tsum_le_tsum hb
    _ = ENNReal.ofReal a * ∫⁻ y in ⋃ i, B i, ENNReal.ofReal (w y) := by
      rw [ENNReal.tsum_mul_left, lintegral_iUnion (fun _ => Metric.isClosed_closedBall.measurableSet) hdis]
    _ ≤ ENNReal.ofReal (a * ∫ y, w y) := by
      rw [ENNReal.ofReal_mul ha, ofReal_integral_eq_lintegral_ofReal hw (Eventually.of_forall hw₀)]
      gcongr
      exact Measure.restrict_le_self

private theorem exists_measurable_disjoint_refinement {X ι : Type*} [MeasurableSpace X]
    [Countable ι] (U : ι → Set X) (hU : ∀ i, MeasurableSet (U i)) :
    ∃ D : ι → Set X, (∀ i, MeasurableSet (D i)) ∧ (∀ i, D i ⊆ U i) ∧
      Pairwise (Disjoint on D) ∧ (⋃ i, D i) = ⋃ i, U i := by
  obtain ⟨e, he⟩ : ∃ e : ι → ℕ, Function.Injective e := Countable.exists_injective_nat ι
  let V (n : ℕ) := ⋃ i, ⋃ (_ : e i = n), U i
  have hV (n : ℕ) : MeasurableSet (V n) := MeasurableSet.iUnion fun i => .iUnion fun _ => hU i
  have heV (i : ι) : V (e i) = U i := by
    ext x
    simp only [V, mem_iUnion]
    constructor
    · rintro ⟨j, hj, hx⟩
      rwa [he hj] at hx
    · exact fun hx => ⟨i, rfl, hx⟩
  refine ⟨fun i => disjointed V (e i), fun i => MeasurableSet.disjointed hV _,
    fun i => (disjointed_subset V (e i)).trans (heV i).subset,
    fun i j hij => disjoint_disjointed V (he.ne hij), ?_⟩
  apply le_antisymm (iUnion_mono fun i => (disjointed_subset V (e i)).trans (heV i).subset)
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  have hmem : x ∈ ⋃ m, V m := Set.mem_iUnion.mpr ⟨e i, (heV i).symm ▸ hi⟩
  rw [← iUnion_disjointed (f := V)] at hmem
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hmem
  have hxV := disjointed_subset V m hm
  simp only [V, mem_iUnion] at hxV
  obtain ⟨j, rfl, _⟩ := hxV
  exact Set.mem_iUnion.mpr ⟨j, hm⟩

private theorem radialTail_integral {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R) :
    let T : Set (Euclidean n) := {x | R < ‖x‖}
    IntegrableOn (fun x : Euclidean n => (‖x‖ ^ (n + 1))⁻¹) T ∧
      (∫ x in T, (‖x‖ ^ (n + 1))⁻¹) =
        (n : ℝ) * volume.real (Metric.ball (0 : Euclidean n) 1) * R⁻¹ := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let F := (Ioi R).indicator (fun r : ℝ => (r ^ (n + 1))⁻¹)
  let H := (Ioi R).indicator (fun r : ℝ => r ^ (-2 : ℝ))
  have hcomp (x : Euclidean n) :
      F ‖x‖ = ({x : Euclidean n | R < ‖x‖} : Set (Euclidean n)).indicator
        (fun x => (‖x‖ ^ (n + 1))⁻¹) x := by
    by_cases h : R < ‖x‖ <;> simp [F, h]
  have he (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      r ^ (Module.finrank ℝ (Euclidean n) - 1) • F r = H r := by
    by_cases ht : r ∈ Ioi R
    · have hr₀ : 0 < r := hr
      unfold F H
      rw [finrank_euclideanSpace_fin, smul_eq_mul, indicator_of_mem ht, indicator_of_mem ht,
        Real.rpow_neg hr₀.le, Real.rpow_two, ← div_eq_mul_inv, inv_eq_one_div,
        div_eq_div_iff (pow_ne_zero _ hr₀.ne') (pow_ne_zero _ hr₀.ne'),
        ← pow_add, show n - 1 + 2 = n + 1 by omega, one_mul]
    · simp [F, H, ht]
  have hs : MeasurableSet ({x : Euclidean n | R < ‖x‖}) :=
    measurableSet_lt measurable_const continuous_norm.measurable
  have heq := funext hcomp
  constructor
  · apply (integrable_indicator_iff hs).mp
    rw [← heq]
    apply (integrable_fun_norm_addHaar (volume : Measure (Euclidean n))).mpr
    apply IntegrableOn.congr_fun _ (fun r hr => (he r hr).symm) measurableSet_Ioi
    have hI := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hR
    exact (hI.integrable_indicator measurableSet_Ioi).integrableOn
  · rw [← integral_indicator hs, ← heq]
    rw [integral_fun_norm_addHaar (volume : Measure (Euclidean n)) F,
      setIntegral_congr_fun measurableSet_Ioi he]
    unfold H
    rw [setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi hR.le), finrank_euclideanSpace_fin,
      integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hR]
    norm_num [nsmul_eq_mul, smul_eq_mul, Real.rpow_neg_one]
    ring

private theorem bounded_pair_tendsto_of_tendstoInMeasure {n : ℕ}
    {u : ℕ → Euclidean n → ℂ} {g φ : Euclidean n → ℂ}
    (hu : ∀ k, AEStronglyMeasurable (u k) volume)
    (hφ : Integrable φ) (h : TendstoInMeasure volume u atTop g)
    {F : ℂ → ℂ} (hF : Continuous F) {M : ℝ} (hM : ∀ z, ‖F z‖ ≤ M) :
    Tendsto (fun k => ∫ x, F (u k x) * φ x) atTop (𝓝 (∫ x, F (g x) * φ x)) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, _, ha⟩ := (h.comp hns).exists_seq_tendsto_ae
  refine ⟨ms, tendsto_integral_of_dominated_convergence (fun x => M * ‖φ x‖)
    (fun k => (hF.comp_aestronglyMeasurable (hu (ns (ms k)))).mul hφ.aestronglyMeasurable)
    (hφ.norm.const_mul M) (fun k => Eventually.of_forall fun x => ?_) ?_⟩
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
  · filter_upwards [ha] with x hx
    exact ((hF.continuousAt.tendsto.comp hx).mul_const (φ x))

private noncomputable def cappedKernel {n : ℕ} (j : Fin n) (a : ℝ) (x : Euclidean n) : ℝ :=
  dimensionalConstant n * (x.ofLp j * (max a ‖x‖)⁻¹ ^ (n + 1))

private theorem cappedKernel_sub_bound {n : ℕ} (j : Fin n) (a : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (x y : Euclidean n) (hx : ρ ≤ ‖x‖) (hy : ρ ≤ ‖y‖) (hy' : ‖y‖ ≤ 3 * ρ) :
    ‖cappedKernel j a x - cappedKernel j a y‖ ≤
      ‖dimensionalConstant n‖ * (1 + 3 * ((n : ℝ) + 1)) * ρ⁻¹ ^ (n + 1) * ‖x - y‖ := by
  let A := max a ‖x‖
  let B := max a ‖y‖
  have hA : ρ ≤ A := hx.trans (le_max_right _ _)
  have hB : ρ ≤ B := hy.trans (le_max_right _ _)
  have hA₀ := hρ.trans_le hA
  have hB₀ := hρ.trans_le hB
  have ha : A⁻¹ ≤ ρ⁻¹ := inv_anti₀ hρ hA
  have hb : B⁻¹ ≤ ρ⁻¹ := inv_anti₀ hρ hB
  have hd : |B - A| ≤ ‖x - y‖ := by
    rw [abs_sub_comm]
    have h := abs_max_sub_max_le_max a ‖x‖ a ‖y‖
    simp only [sub_self, abs_zero, max_eq_right (abs_nonneg (‖x‖ - ‖y‖))] at h
    exact h.trans (abs_norm_sub_norm_le x y)
  have hd' : |A⁻¹ - B⁻¹| ≤ ‖x - y‖ * (ρ⁻¹ * ρ⁻¹) := by
    have he : A⁻¹ - B⁻¹ = (B - A) * (A⁻¹ * B⁻¹) := by
      field_simp [hA₀.ne', hB₀.ne']
    rw [he, abs_mul, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hA₀.le) (inv_nonneg.mpr hB₀.le))]
    gcongr
  have hp : |A⁻¹ ^ (n + 1) - B⁻¹ ^ (n + 1)| ≤
      ‖x - y‖ * ((n : ℝ) + 1) * ρ⁻¹ ^ (n + 1 + 1) := by
    have h := abs_pow_sub_pow_le (a := A⁻¹) (b := B⁻¹) (n := n + 1)
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, abs_of_nonneg (inv_nonneg.mpr hA₀.le),
      abs_of_nonneg (inv_nonneg.mpr hB₀.le)] at h
    apply h.trans
    rw [pow_succ' _ (n + 1), pow_succ' _ n]
    calc
      _ ≤ (‖x - y‖ * (ρ⁻¹ * ρ⁻¹)) * ((n : ℝ) + 1) * ρ⁻¹ ^ n := by
        gcongr
        exact max_le ha hb
      _ = _ := by ring
  have hj : |x.ofLp j - y.ofLp j| ≤ ‖x - y‖ := by
    simpa only [Real.norm_eq_abs, PiLp.sub_apply] using (PiLp.norm_apply_le (x - y) j)
  have hj' : |y.ofLp j| ≤ 3 * ρ := ((Real.norm_eq_abs _).symm ▸ PiLp.norm_apply_le y j).trans hy'
  unfold cappedKernel
  rw [← mul_sub, norm_mul, Real.norm_eq_abs]
  change |dimensionalConstant n| * |x.ofLp j * A⁻¹ ^ (n + 1) - y.ofLp j * B⁻¹ ^ (n + 1)| ≤ _
  rw [show x.ofLp j * A⁻¹ ^ (n + 1) - y.ofLp j * B⁻¹ ^ (n + 1) =
    (x.ofLp j - y.ofLp j) * A⁻¹ ^ (n + 1) +
      y.ofLp j * (A⁻¹ ^ (n + 1) - B⁻¹ ^ (n + 1)) by ring]
  rw [show |dimensionalConstant n| * (1 + 3 * ((n : ℝ) + 1)) * ρ⁻¹ ^ (n + 1) * ‖x - y‖ =
    |dimensionalConstant n| * ((1 + 3 * ((n : ℝ) + 1)) * ρ⁻¹ ^ (n + 1) * ‖x - y‖) by ring]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    _ ≤ |(x.ofLp j - y.ofLp j) * A⁻¹ ^ (n + 1)| +
        |y.ofLp j * (A⁻¹ ^ (n + 1) - B⁻¹ ^ (n + 1))| := abs_add_le ..
    _ ≤ ‖x - y‖ * ρ⁻¹ ^ (n + 1) +
        (3 * ρ) * (‖x - y‖ * ((n : ℝ) + 1) * ρ⁻¹ ^ (n + 1 + 1)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hA₀.le) _)]
      gcongr
    _ = _ := by
      rw [pow_succ' _ (n + 1)]
      have he : (3 * ρ) * (‖x - y‖ * ((n : ℝ) + 1) * (ρ⁻¹ * ρ⁻¹ ^ (n + 1))) =
        (ρ * ρ⁻¹) * (3 * ‖x - y‖ * ((n : ℝ) + 1) * ρ⁻¹ ^ (n + 1)) := by ring
      rw [he, mul_inv_cancel₀ hρ.ne', one_mul]
      ring

private noncomputable def capCorrection {n : ℕ} (j : Fin n) : Euclidean n → ℂ :=
  (Metric.ball 0 1).indicator (fun x => ((dimensionalConstant n * x.ofLp j : ℝ) : ℂ))

private theorem capCorrection_integrable {n : ℕ} (j : Fin n) :
    Integrable (capCorrection j) := by
  apply (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
  have hc : Continuous (fun x : Euclidean n => ((dimensionalConstant n * x.ofLp j : ℝ) : ℂ)) := by
    fun_prop
  exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Euclidean n) 1)).mono_set
    Metric.ball_subset_closedBall

private theorem capCorrection_zero_integral {n : ℕ} (j : Fin n) : ∫ x, capCorrection j x = 0 := by
  have hodd (x : Euclidean n) : capCorrection j (-x) = -capCorrection j x := by
    by_cases hx : ‖x‖ < 1 <;>
      simp [capCorrection, Metric.mem_ball, dist_zero_right, norm_neg, hx, PiLp.neg_apply]
  have he : (∫ x, capCorrection j x) = -∫ x, capCorrection j x := by
    calc
      _ = ∫ x, capCorrection j (-x) := (integral_neg_eq_self (capCorrection j) volume).symm
      _ = _ := by simp only [hodd, integral_neg]
  linear_combination (1 / 2 : ℂ) * he

private theorem cappedKernel_comparison {n : ℕ} (j : Fin n) {a : ℝ} (ha : 0 < a)
    (x : Euclidean n) :
    (cappedKernel j a x : ℂ) = (truncatedKernel j a x : ℂ) + rescaledKernel (capCorrection j) a x := by
  have hnorm : ‖a⁻¹ • x‖ = a⁻¹ * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
  have he : ‖a⁻¹ • x‖ < 1 ↔ ‖x‖ < a := by
    rw [hnorm, ← div_eq_inv_mul, div_lt_iff₀ ha, one_mul]
  by_cases hx : a ≤ ‖x‖
  · have hnot : a⁻¹ • x ∉ Metric.ball (0 : Euclidean n) 1 := by
      simpa only [Metric.mem_ball, dist_zero_right, he, not_lt] using hx
    simp only [cappedKernel, truncatedKernel, max_eq_right hx, if_pos hx, rescaledKernel,
      capCorrection, indicator_of_notMem hnot, mul_zero, add_zero, inv_pow, div_eq_mul_inv]
  · have hx' : ‖x‖ < a := lt_of_not_ge hx
    have hmem : a⁻¹ • x ∈ Metric.ball (0 : Euclidean n) 1 := by
      simpa only [Metric.mem_ball, dist_zero_right, he] using hx'
    simp only [cappedKernel, truncatedKernel, max_eq_left hx'.le, if_neg hx, rescaledKernel,
      capCorrection, indicator_of_mem hmem, Complex.ofReal_zero, zero_add, PiLp.smul_apply,
      smul_eq_mul, ← Complex.ofReal_mul]
    norm_cast
    rw [pow_succ]
    ring

private noncomputable def capComplex {n : ℕ} (j : Fin n) (a : ℝ) (x : Euclidean n) : ℂ :=
  cappedKernel j a x

private theorem capComplex_continuous {n : ℕ} (j : Fin n) {a : ℝ} (ha : 0 < a) :
    Continuous (capComplex j a) := by
  unfold capComplex cappedKernel
  apply Complex.continuous_ofReal.comp
  refine continuous_const.mul ((by fun_prop : Continuous fun x : Euclidean n => x.ofLp j).mul ?_)
  exact ((continuous_const.max continuous_norm).inv₀
    (fun x => (ha.trans_le (le_max_left a ‖x‖)).ne')).pow _

private theorem capComplex_bound {n : ℕ} (j : Fin n) {a : ℝ} (ha : 0 < a)
    (x : Euclidean n) : ‖capComplex j a x‖ ≤ ‖dimensionalConstant n‖ * a⁻¹ ^ n := by
  have hA : 0 < max a ‖x‖ := ha.trans_le (le_max_left _ _)
  have hinv : (max a ‖x‖)⁻¹ ≤ a⁻¹ := inv_anti₀ ha (le_max_left _ _)
  rw [capComplex, Complex.norm_real, cappedKernel, norm_mul, norm_mul,
    Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hA.le) _)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ max a ‖x‖ * (max a ‖x‖)⁻¹ ^ (n + 1) := by
      gcongr
      exact (PiLp.norm_apply_le x j).trans (le_max_right _ _)
    _ = (max a ‖x‖)⁻¹ ^ n := by
      rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hA.ne', one_mul]
    _ ≤ _ := pow_le_pow_left₀ (inv_nonneg.mpr hA.le) hinv _

private noncomputable def capConstant (n : ℕ) : ℝ :=
  ‖dimensionalConstant n‖ * (1 + 3 * ((n : ℝ) + 1)) * 2 ^ (n + 1)

private noncomputable def atomEnvelope {n : ℕ} (c : Euclidean n) (r : ℝ) (x : Euclidean n) : ℝ :=
  capConstant n * (4 * r) *
    ({z : Euclidean n | 8 * r < ‖z‖} : Set (Euclidean n)).indicator
      (fun z => (‖z‖ ^ (n + 1))⁻¹) (x - c)

private theorem atomEnvelope_nonneg {n : ℕ} (c : Euclidean n) {r : ℝ} (hr : 0 < r)
    (x : Euclidean n) : 0 ≤ atomEnvelope c r x := by
  unfold atomEnvelope capConstant
  apply mul_nonneg (by positivity)
  exact indicator_nonneg (fun _ _ => by positivity) _

private theorem atomEnvelope_integral {n : ℕ} (hn : 0 < n) (c : Euclidean n) {r : ℝ}
    (hr : 0 < r) :
    Integrable (atomEnvelope c r) ∧
    (∫ x, atomEnvelope c r x) = capConstant n * ((n : ℝ) *
      volume.real (Metric.ball (0 : Euclidean n) 1)) / 2 := by
  let T : Set (Euclidean n) := {z | 8 * r < ‖z‖}
  have hT : MeasurableSet T := measurableSet_lt measurable_const continuous_norm.measurable
  have htail := radialTail_integral hn (R := 8 * r) (by positivity)
  change IntegrableOn (fun z : Euclidean n => (‖z‖ ^ (n + 1))⁻¹) T ∧ _ at htail
  refine ⟨((htail.1.integrable_indicator hT).comp_sub_right c).const_mul _, ?_⟩
  unfold atomEnvelope
  rw [integral_const_mul, integral_sub_right_eq_self, integral_indicator hT, htail.2]
  field_simp
  <;> ring

private theorem capConv_atom_bound {n : ℕ} (j : Fin n) {a : ℝ} (ha : 0 < a)
    (c : Euclidean n) {r : ℝ} (hr : 0 < r)
    {b : Euclidean n → ℂ} (hb : Integrable b) (hb₀ : ∫ y, b y = 0)
    (hbs : ∀ y ∉ Metric.closedBall c (4 * r), b y = 0)
    (x : Euclidean n) (hx : x ∉ Metric.closedBall c (8 * r)) :
    ‖(capComplex j a ⋆[ContinuousLinearMap.mul ℂ ℂ] b) x‖ ≤
      atomEnvelope c r x * ∫ y, ‖b y‖ := by
  have hx' : 8 * r < ‖x - c‖ := by simpa only [Metric.mem_closedBall, dist_eq_norm, not_le] using hx
  rw [convolution_eq_swap]
  change ‖∫ y, capComplex j a (x - y) * b y‖ ≤ _
  have hprod : Integrable (fun y => capComplex j a (x - y) * b y) := by
    refine (hb.norm.const_mul (‖dimensionalConstant n‖ * a⁻¹ ^ n)).mono'
      (((capComplex_continuous j ha).comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        hb.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (capComplex_bound j ha _) (norm_nonneg _)
  have he : (∫ y, capComplex j a (x - y) * b y) =
      ∫ y, (capComplex j a (x - y) - capComplex j a (x - c)) * b y := by
    simp_rw [sub_mul]
    rw [integral_sub hprod (hb.const_mul _), integral_const_mul, hb₀, mul_zero, sub_zero]
  rw [he, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hb.norm.const_mul _)
  refine Eventually.of_forall fun y => ?_
  rw [norm_mul]
  by_cases hy : y ∈ Metric.closedBall c (4 * r)
  · have hy' : ‖y - c‖ ≤ 4 * r := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hy
    have ht := norm_sub_le (x - y) (c - y)
    have ht' : ‖x - c‖ ≤ ‖x - y‖ + ‖y - c‖ := by
      rwa [sub_sub_sub_cancel_right, norm_sub_rev c y] at ht
    let ρ := ‖x - c‖ / 2
    have hρ : 0 < ρ := by dsimp [ρ]; linarith
    have hxy : ρ ≤ ‖x - y‖ := by dsimp [ρ]; linarith
    have hxc : ρ ≤ ‖x - c‖ := by dsimp [ρ]; linarith
    have hxc' : ‖x - c‖ ≤ 3 * ρ := by dsimp [ρ]; linarith
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [capComplex, capComplex, ← Complex.ofReal_sub, Complex.norm_real]
    refine (cappedKernel_sub_bound j a hρ _ _ hxy hxc hxc').trans ?_
    rw [sub_sub_sub_cancel_left, norm_sub_rev c y]
    unfold atomEnvelope capConstant
    rw [indicator_of_mem (show x - c ∈ {z : Euclidean n | 8 * r < ‖z‖} from hx')]
    have hpow : ρ⁻¹ ^ (n + 1) = 2 ^ (n + 1) * (‖x - c‖ ^ (n + 1))⁻¹ := by
      simp [ρ, inv_div, div_eq_mul_inv, mul_pow]
    rw [hpow]
    calc
      _ ≤ ‖dimensionalConstant n‖ * (1 + 3 * ((n : ℝ) + 1)) *
          (2 ^ (n + 1) * (‖x - c‖ ^ (n + 1))⁻¹) * (4 * r) := by gcongr
      _ = _ := by ring
  · simp [hbs y hy]

private theorem lintegral_enorm_tsum_le {X ι : Type*} [MeasurableSpace X] [Countable ι]
    {μ : Measure X} {b : ι → X → ℂ}
    (hb : ∀ i, AEStronglyMeasurable (b i) μ) :
    (∫⁻ x, ‖∑' i, b i x‖ₑ ∂μ) ≤ ∑' i, ∫⁻ x, ‖b i x‖ₑ ∂μ := by
  rw [← lintegral_tsum (fun i => (hb i).enorm)]
  exact lintegral_mono fun _ => enorm_tsum_le_tsum_enorm

private theorem aeStronglyMeasurable_tsum_of_l1 {X ι : Type*} [MeasurableSpace X]
    [Countable ι] {μ : Measure X} {b : ι → X → ℂ}
    (hb : ∀ i, AEStronglyMeasurable (b i) μ)
    (hfin : ∑' i, ∫⁻ x, ‖b i x‖ₑ ∂μ ≠ ∞) :
    AEStronglyMeasurable (fun x => ∑' i, b i x) μ := by
  have hsum := summable_norm_of_tsum_eLpNorm_ne_top (p := 1) le_rfl hb
    (by simpa only [eLpNorm_one_eq_lintegral_enorm] using hfin)
  apply aestronglyMeasurable_of_tendsto_ae
    (Filter.atTop : Filter (Finset ι)) (f := fun s x => ∑ i ∈ s, b i x)
  · intro s
    convert Finset.aestronglyMeasurable_sum s (fun i _ => hb i) using 1
    funext x
    rw [Finset.sum_apply]
  · filter_upwards [hsum] with x hx
    exact hx.of_norm.hasSum

private theorem capConv_atoms_off {n : ℕ} (j : Fin n) {ι : Type*} [Countable ι]
    (c : ι → Euclidean n) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (b : ι → Euclidean n → ℂ) (hb : ∀ i, Integrable (b i))
    (hb₀ : ∀ i, ∫ y, b i y = 0)
    (hbs : ∀ i y, y ∉ Metric.closedBall (c i) (4 * r i) → b i y = 0)
    (hfin : ∑' i, ∫⁻ y, ‖b i y‖ₑ ≠ ∞) {a : ℝ} (ha : 0 < a) :
    let E := ⋃ i, Metric.closedBall (c i) (8 * r i)
    (∫⁻ x in Eᶜ, ‖(capComplex j a ⋆[ContinuousLinearMap.mul ℂ ℂ]
      (fun y => ∑' i, b i y)) x‖ₑ) ≤
      ENNReal.ofReal (capConstant n * ((n : ℝ) *
        volume.real (Metric.ball (0 : Euclidean n) 1)) / 2) *
        ∑' i, ∫⁻ y, ‖b i y‖ₑ := by
  intro E
  let K := capComplex j a
  let T (i : ι) := K ⋆[ContinuousLinearMap.mul ℂ ℂ] b i
  let A (i : ι) := atomEnvelope (c i) (r i)
  let C := capConstant n * ((n : ℝ) * volume.real (Metric.ball (0 : Euclidean n) 1)) / 2
  have hK : Continuous K := capComplex_continuous j ha
  have he (x : Euclidean n) : (K ⋆[ContinuousLinearMap.mul ℂ ℂ]
      (fun y => ∑' i, b i y)) x = ∑' i, T i x := by
    simp only [T, convolution_eq_swap, ContinuousLinearMap.mul_apply']
    simp_rw [← tsum_mul_left]
    apply integral_tsum (fun i =>
      ((hK.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        (hb i).aestronglyMeasurable))
    let C₀ := ENNReal.ofReal (‖dimensionalConstant n‖ * a⁻¹ ^ n)
    apply ne_of_lt
    calc
      _ ≤ ∑' i, C₀ * ∫⁻ y, ‖b i y‖ₑ := by
        refine ENNReal.tsum_le_tsum fun i => ?_
        rw [← lintegral_const_mul'' _ (hb i).aestronglyMeasurable.enorm]
        apply lintegral_mono
        intro y
        change ‖K (x - y) * b i y‖ₑ ≤ C₀ * ‖b i y‖ₑ
        rw [enorm_mul]
        gcongr
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (capComplex_bound j ha _)
      _ < ∞ := by
        rw [ENNReal.tsum_mul_left]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin.lt_top
  have hAm (i : ι) : AEMeasurable (fun x => ENNReal.ofReal (A i x))
      (volume.restrict Eᶜ) :=
    ((atomEnvelope_integral (Nat.zero_lt_of_lt j.isLt) _ (hr i)).1.aemeasurable.ennreal_ofReal).restrict
  have hAi (i : ι) : (∫⁻ x in Eᶜ, ENNReal.ofReal (A i x)) ≤ ENNReal.ofReal C := by
    refine (lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)).trans_eq ?_
    have H := atomEnvelope_integral (Nat.zero_lt_of_lt j.isLt) (c i) (hr i)
    rw [← ofReal_integral_eq_lintegral_ofReal H.1
      (Eventually.of_forall (atomEnvelope_nonneg (c i) (hr i))), H.2]
  calc
    _ ≤ ∫⁻ x in Eᶜ, ∑' i, ENNReal.ofReal (A i x) * ∫⁻ y, ‖b i y‖ₑ := by
      apply lintegral_mono_ae
      rw [ae_restrict_iff' (MeasurableSet.iUnion fun _ => Metric.isClosed_closedBall.measurableSet).compl]
      refine Eventually.of_forall fun x hx => ?_
      rw [he]
      refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun i => ?_)
      rw [← ofReal_norm (T i x), ← ofReal_integral_norm_eq_lintegral_enorm (hb i),
        ← ENNReal.ofReal_mul (atomEnvelope_nonneg (c i) (hr i) x)]
      exact ENNReal.ofReal_le_ofReal
        (capConv_atom_bound j ha (c i) (hr i) (hb i) (hb₀ i) (fun y => hbs i y) x
          (fun hx' => hx (mem_iUnion.mpr ⟨i, hx'⟩)))
    _ = ∑' i, (∫⁻ x in Eᶜ, ENNReal.ofReal (A i x)) * ∫⁻ y, ‖b i y‖ₑ := by
      rw [lintegral_tsum (fun i => (hAm i).mul_const _)]
      simp_rw [lintegral_mul_const'' _ (hAm _)]
    _ ≤ _ := by
      rw [← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum fun i => by gcongr; exact hAi i

private theorem disjoint_indicator_summable {X ι : Type*} (S : ι → Set X)
    (hS : Pairwise (Disjoint on S)) (v : ι → X → ℂ) (x : X) :
    Summable (fun i => (S i).indicator (v i) x) := by
  classical
  by_cases h : ∃ i, x ∈ S i
  · obtain ⟨i, hi⟩ := h
    refine summable_of_ne_finset_zero (s := {i}) fun j hj => ?_
    apply indicator_of_notMem
    intro hx
    exact Set.disjoint_left.mp (hS (by simpa using hj)) hx hi
  · push_neg at h
    simp [indicator_of_notMem (h _), h]

private theorem disjoint_indicator_tsum_at {X ι : Type*} {S : ι → Set X}
    (hS : Pairwise (Disjoint on S)) (v : ι → X → ℂ) {x : X} {i : ι} (hi : x ∈ S i) :
    (∑' j, (S j).indicator (v j) x) = v i x := by
  classical
  rw [tsum_eq_single i, indicator_of_mem hi]
  intro j hji
  exact indicator_of_notMem (fun hj => Set.disjoint_left.mp (hS hji) hj hi) _

private theorem capConv_aestronglyMeasurable {n : ℕ} (j : Fin n) {a : ℝ} (ha : 0 < a)
    {b : Euclidean n → ℂ} (hb : Integrable b) :
    AEStronglyMeasurable (capComplex j a ⋆[ContinuousLinearMap.mul ℂ ℂ] b) volume :=
  ((capComplex_continuous j ha).aestronglyMeasurable.convolution_integrand
    (ContinuousLinearMap.mul ℂ ℂ) hb.aestronglyMeasurable).integral_prod_right'

private noncomputable def capIntegralConstant (n : ℕ) : ℝ :=
  capConstant n * ((n : ℝ) * volume.real (Metric.ball (0 : Euclidean n) 1)) / 2

private theorem capIntegralConstant_nonneg (n : ℕ) : 0 ≤ capIntegralConstant n := by
  unfold capIntegralConstant capConstant
  positivity

private theorem cap_decomposition {n : ℕ} (j : Fin n) {v : Euclidean n → ℂ}
    (hv : Integrable v) {L : ℝ} (hL : 0 < L) :
    ∃ (b : Euclidean n → ℂ) (E : Set (Euclidean n)),
      Integrable b ∧ MeasurableSet E ∧
      (∫ x, ‖b x‖) ≤ 2 * (∫ x, ‖v x‖) ∧
      volume E ≤ ENNReal.ofReal (8 ^ n / L * ∫ x, ‖v x‖) ∧
      (∀ᵐ x ∂volume, ‖v x - b x‖ ≤ (1 + 4 ^ n) * L) ∧
      ∀ a > 0, IntegrableOn (capComplex j a ⋆[ContinuousLinearMap.mul ℂ ℂ] b) Eᶜ ∧
        (∫ x in Eᶜ, ‖(capComplex j a ⋆[ContinuousLinearMap.mul ℂ ℂ] b) x‖) ≤
          capIntegralConstant n * (2 * ∫ x, ‖v x‖) := by
  classical
  obtain ⟨u, hcount, hdis, hbad, hgood, hcover⟩ :=
    badBall_cover (Nat.zero_lt_of_lt j.isLt) hv.norm (fun _ => norm_nonneg _) hL
  letI : Countable u := hcount.to_subtype
  let c (i : u) := i.val.1
  let r (i : u) := i.val.2
  let B (i : u) := Metric.closedBall (c i) (r i)
  let U (i : u) := Metric.closedBall (c i) (4 * r i)
  let E := ⋃ i, Metric.closedBall (c i) (8 * r i)
  have hhr (i : u) : 0 < r i := (hbad i i.property).1
  have hB (i : u) : MeasurableSet (B i) := Metric.isClosed_closedBall.measurableSet
  have hU (i : u) : MeasurableSet (U i) := Metric.isClosed_closedBall.measurableSet
  have hE : MeasurableSet E := MeasurableSet.iUnion fun _ => Metric.isClosed_closedBall.measurableSet
  have hBd : Pairwise (Disjoint on B) := fun i i' h =>
    hdis i.property i'.property (Subtype.val_injective.ne h)
  have hBU (i : u) : B i ⊆ U i :=
    Metric.closedBall_subset_closedBall (by have := hhr i; linarith)
  obtain ⟨D, hD, hDU, hDd, hUnion⟩ := exists_measurable_disjoint_refinement U hU
  -- Replace the mass on each refined set by a constant on its disjoint ball.
  let m (i : u) : ℂ := (volume.real (B i))⁻¹ • ∫ x in D i, v x
  let p (i : u) := (D i).indicator v
  let q (i : u) := (B i).indicator (fun _ => m i)
  let z (i : u) := p i - q i
  have hBpos (i : u) : 0 < volume.real (B i) :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume _ (hhr i)).ne'
      measure_closedBall_lt_top.ne
  have hp (i : u) : Integrable (p i) := hv.integrableOn.integrable_indicator (hD i)
  have hq (i : u) : Integrable (q i) :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator (hB i)
  have hz (i : u) : Integrable (z i) := (hp i).sub (hq i)
  have hqnorm (i : u) : (∫ x, ‖q i x‖) = volume.real (B i) * ‖m i‖ := by
    change (∫ x, ‖(B i).indicator (fun _ => m i) x‖) = _
    calc
      _ = ∫ x, (B i).indicator (fun _ => ‖m i‖) x := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by by_cases hx : x ∈ B i <;> simp [hx]
      _ = _ := by rw [integral_indicator_const _ (hB i), smul_eq_mul]
  have hmnorm (i : u) : volume.real (B i) * ‖m i‖ ≤ ∫ x in D i, ‖v x‖ := by
    dsimp only [m]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hBpos i).le), ← mul_assoc,
      mul_inv_cancel₀ (hBpos i).ne', one_mul]
    exact norm_integral_le_integral_norm _
  have hmB (i : u) : ‖m i‖ ≤ 4 ^ n * L := by
    have hvol : volume.real (U i) = 4 ^ n * volume.real (B i) := by
      change volume.real (Metric.closedBall (c i) (4 * r i)) =
        4 ^ n * volume.real (Metric.closedBall (c i) (r i))
      rw [Measure.addHaar_real_closedBall' volume _ (by have := hhr i; positivity),
        Measure.addHaar_real_closedBall' volume _ (hhr i).le, finrank_euclideanSpace_fin,
        mul_pow, mul_assoc]
    have hbnd := (hmnorm i).trans (setIntegral_mono_set hv.norm.integrableOn
      (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall (hDU i)))
    have he := hbnd.trans (hgood i i.property)
    rw [show Metric.closedBall (i : Euclidean n × ℝ).1 (4 * (i : Euclidean n × ℝ).2) = U i from rfl,
      hvol, show L * (4 ^ n * volume.real (B i)) =
        volume.real (B i) * (4 ^ n * L) by ring] at he
    exact (mul_le_mul_iff_of_pos_left (hBpos i)).mp he
  have hz0 (i : u) : (∫ x, z i x) = 0 := by
    change (∫ x, p i x - q i x) = 0
    rw [integral_sub (hp i) (hq i)]
    change (∫ x, (D i).indicator v x) - (∫ x, (B i).indicator (fun _ => m i) x) = _
    rw [integral_indicator (hD i), integral_indicator_const _ (hB i)]
    change _ - (volume.real (B i)) • ((volume.real (B i))⁻¹ • _) = 0
    rw [smul_smul, mul_inv_cancel₀ (hBpos i).ne', one_smul, sub_self]
  have hzs (i : u) (x : Euclidean n) (hx : x ∉ U i) : z i x = 0 := by
    simp [z, p, q, indicator_of_notMem (fun h => hx (hDU i h)),
      indicator_of_notMem (fun h => hx (hBU i h))]
  let mass := ∫⁻ x, ‖v x‖ₑ
  have hmasslt : mass < ∞ := hasFiniteIntegral_iff_enorm.mp hv.2
  have hsum : (∑' i, ∫⁻ x, ‖z i x‖ₑ) ≤ 2 * mass := by
    calc
      _ ≤ ∑' i, 2 * ∫⁻ x in D i, ‖v x‖ₑ := by
        apply ENNReal.tsum_le_tsum
        intro i
        have hp' : (∫⁻ x, ‖p i x‖ₑ) = ∫⁻ x in D i, ‖v x‖ₑ := by
          simp only [p, enorm_indicator_eq_indicator_enorm, lintegral_indicator (hD i)]
        have hq' : (∫⁻ x, ‖q i x‖ₑ) ≤ ∫⁻ x in D i, ‖v x‖ₑ := by
          rw [← ofReal_integral_norm_eq_lintegral_enorm (hq i),
            ← ofReal_integral_norm_eq_lintegral_enorm hv.integrableOn, hqnorm]
          exact ENNReal.ofReal_le_ofReal (hmnorm i)
        calc
          _ ≤ ∫⁻ x, ‖p i x‖ₑ + ‖q i x‖ₑ := lintegral_mono fun x => enorm_sub_le
          _ ≤ _ := by
            rw [lintegral_add_left' (hp i).1.enorm, hp', two_mul]
            gcongr
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_left, ← lintegral_iUnion hD hDd]
        gcongr
        exact lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)
  have hfin : (∑' i, ∫⁻ x, ‖z i x‖ₑ) ≠ ∞ :=
    (hsum.trans_lt (ENNReal.mul_lt_top (by norm_num) hmasslt)).ne
  let b (x : Euclidean n) := ∑' i, z i x
  have hb : Integrable b := ⟨aeStronglyMeasurable_tsum_of_l1 (fun i => (hz i).1) hfin,
    hasFiniteIntegral_iff_enorm.mpr ((lintegral_enorm_tsum_le (fun i => (hz i).1)).trans_lt hfin.lt_top)⟩
  have hbn : (∫ x, ‖b x‖) ≤ 2 * ∫ x, ‖v x‖ := by
    have he : (∫⁻ x, ‖b x‖ₑ) ≤ 2 * mass :=
      (lintegral_enorm_tsum_le (fun i => (hz i).1)).trans hsum
    rw [integral_norm_eq_lintegral_enorm hb.1, integral_norm_eq_lintegral_enorm hv.1]
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] using
      ENNReal.toReal_mono (ENNReal.mul_lt_top (by norm_num) hmasslt).ne he
  refine ⟨b, E, hb, hE, hbn,
    badBall_enlarged_measure hv.norm (fun _ => norm_nonneg _) c r hhr hL hBd
      (fun i => (hbad i i.property).2.le) (by norm_num), ?_, ?_⟩
  · filter_upwards [hcover] with x hx
    have he : b x = (∑' i, p i x) - ∑' i, q i x :=
      (disjoint_indicator_summable D hDd (fun _ => v) x).tsum_sub
        (disjoint_indicator_summable B hBd (fun i _ => m i) x)
    by_cases hxu : x ∈ ⋃ i, U i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hUnion.symm ▸ hxu)
      rw [he, show (∑' i, p i x) = v x from disjoint_indicator_tsum_at hDd (fun _ => v) hi,
        sub_sub_cancel]
      have hm : ‖∑' i, q i x‖ ≤ 4 ^ n * L := by
        by_cases hxB : ∃ i, x ∈ B i
        · obtain ⟨i, hi⟩ := hxB
          rw [show (∑' i, q i x) = m i from disjoint_indicator_tsum_at hBd (fun i _ => m i) hi]
          exact hmB i
        · push_neg at hxB
          simp [q, hxB, show 0 ≤ (4 : ℝ) ^ n * L by positivity]
      linarith
    · have hzsum : b x = 0 := by
        have hzero : ∀ i, z i x = 0 := fun i => hzs i x (fun h => hxu (mem_iUnion.mpr ⟨i, h⟩))
        simp [b, hzero]
      rw [hzsum, sub_zero]
      have hle : ‖v x‖ ≤ L := le_of_not_gt fun h => by
        obtain ⟨i, hi, hx'⟩ := hx h
        exact hxu (mem_iUnion.mpr ⟨⟨i, hi⟩, hx'⟩)
      have : 0 ≤ (4 : ℝ) ^ n * L := by positivity
      nlinarith only [hle, this]
  · intro a ha
    have hcap := capConv_atoms_off j c r hhr z hz hz0 hzs hfin ha
    change (∫⁻ x in Eᶜ, ‖(capComplex j a ⋆[ContinuousLinearMap.mul ℂ ℂ] b) x‖ₑ) ≤
      ENNReal.ofReal (capIntegralConstant n) * ∑' i, ∫⁻ y, ‖z i y‖ₑ at hcap
    have hle := hcap.trans (show _ ≤ ENNReal.ofReal (capIntegralConstant n) * (2 * mass) by gcongr)
    have hlt : ENNReal.ofReal (capIntegralConstant n) * (2 * mass) < ∞ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top (by norm_num) hmasslt)
    refine ⟨⟨(capConv_aestronglyMeasurable j ha hb).restrict,
      hasFiniteIntegral_iff_enorm.mpr (hle.trans_lt hlt)⟩, ?_⟩
    rw [integral_norm_eq_lintegral_enorm (capConv_aestronglyMeasurable j ha hb).restrict,
      integral_norm_eq_lintegral_enorm hv.1]
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (capIntegralConstant_nonneg n)] using ENNReal.toReal_mono hlt.ne hle

private theorem heatConv_add {n : ℕ} (j : Fin n) (k : ℕ) {v b : Euclidean n → ℂ}
    (hv : Integrable v) (hb : Integrable b) :
    (heatKernel j k ⋆[ContinuousLinearMap.mul ℂ ℂ] (v + b)) =ᵐ[volume]
      (heatKernel j k ⋆[ContinuousLinearMap.mul ℂ ℂ] v) +
      (heatKernel j k ⋆[ContinuousLinearMap.mul ℂ ℂ] b) := by
  have hK := (heatKernel_fourier j).1 k
  filter_upwards [hK.ae_convolution_exists (ContinuousLinearMap.mul ℂ ℂ) hv,
    hK.ae_convolution_exists (ContinuousLinearMap.mul ℂ ℂ) hb] with x hx hy
  simpa only [convolution_mul, Pi.add_apply, mul_add,
    ContinuousLinearMap.mul_apply'] using integral_add hx hy

private noncomputable def heatCapCorrection {n : ℕ} (j : Fin n) : Euclidean n → ℂ :=
  comparisonKernel j - capCorrection j

private theorem heatCapCorrection_integrable {n : ℕ} (j : Fin n) :
    Integrable (heatCapCorrection j) :=
  (comparisonKernel_integrable j).sub (capCorrection_integrable j)

private theorem heatCapCorrection_zero {n : ℕ} (j : Fin n) :
    (∫ x, heatCapCorrection j x) = 0 := by
  change (∫ x, comparisonKernel j x - capCorrection j x) = 0
  rw [integral_sub (comparisonKernel_integrable j) (capCorrection_integrable j),
    comparisonKernel_zero_integral, capCorrection_zero_integral, sub_zero]

private theorem heatConv_cap_comparison {n : ℕ} (j : Fin n) (k : ℕ)
    {b : Euclidean n → ℂ} (hb : Integrable b) :
    let R : ℝ := (k : ℝ) + 1
    let a : ℝ := R⁻¹
    (heatKernel j k ⋆[ContinuousLinearMap.mul ℂ ℂ] b) =ᵐ[volume]
      fun x => (capComplex j a ⋆[ContinuousLinearMap.mul ℂ ℂ] b) x +
        (rescaledKernel (heatCapCorrection j) a ⋆[ContinuousLinearMap.mul ℂ ℂ] b) x -
        (lowerHeat j R ⋆[ContinuousLinearMap.mul ℂ ℂ] b) x := by
  intro R a
  have hR : 0 < R := by dsimp [R]; positivity
  have ha : 0 < a := inv_pos.mpr hR
  have hq := rescaledKernel_integrable (heatCapCorrection_integrable j) ha.ne'
  have hc := hq.ae_convolution_exists (ContinuousLinearMap.mul ℂ ℂ) hb
  filter_upwards [hc] with x hx
  have hcap := boundedKernel_mul_integrable
    (capComplex_continuous j ha).aestronglyMeasurable (capComplex_bound j ha) hb x
  have hlow := boundedKernel_mul_integrable
    (lowerHeat_stronglyMeasurable j R).aestronglyMeasurable (lowerHeat_bound j hR) hb x
  simp only [convolution_mul]
  change Integrable (fun z => rescaledKernel (heatCapCorrection j) a z * b (x - z)) at hx
  have hi := integral_sub (hcap.add hx) hlow
  simp only [Pi.add_apply] at hi
  rw [← integral_add hcap hx, ← hi]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  have he := heatKernel_comparison j k z
  change heatKernel j k z =
    (truncatedKernel j a z : ℂ) + rescaledKernel (comparisonKernel j) a z - lowerHeat j R z at he
  dsimp only
  rw [he, capComplex, cappedKernel_comparison j ha]
  simp only [rescaledKernel, heatCapCorrection, Pi.sub_apply]
  ring

private theorem heatConv_sq_bound {n : ℕ} (j : Fin n) (k : ℕ)
    {v : Euclidean n → ℂ} (hv : Integrable v) {B : ℝ}
    (hB : ∀ᵐ x ∂volume, ‖v x‖ ≤ B) :
    Integrable (fun x => ‖(heatKernel j k ⋆[ContinuousLinearMap.mul ℂ ℂ] v) x‖ ^ 2) ∧
      (∫ x, ‖(heatKernel j k ⋆[ContinuousLinearMap.mul ℂ ℂ] v) x‖ ^ 2) ≤ B * ∫ x, ‖v x‖ := by
  let u := heatKernel j k ⋆[ContinuousLinearMap.mul ℂ ℂ] v
  have hvq : Integrable (fun x => ‖v x‖ ^ 2) := by
    apply (hv.norm.const_mul B).mono' (by fun_prop)
    filter_upwards [hB] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _), pow_two]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hv₂ := (memLp_two_iff_integrable_sq_norm hv.1).mpr hvq
  have hu₂ : MemLp u 2 volume := heatKernel_convolution_memLp_two j k hv
  have norm_eq {f : Euclidean n → ℂ} (hf : MemLp f 2 volume) :
      ‖hf.toLp f‖ = Real.sqrt (∫ x, ‖f x‖ ^ 2) := by
    rw [Lp.norm_def, eLpNorm_congr_ae hf.coeFn_toLp, toReal_eLpNorm hf.1,
      lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.1]
    norm_num [← Real.sqrt_eq_rpow, Real.rpow_two]
  have hle := heatKernel_L2_bound j k hv hv₂ hu₂
  rw [norm_eq hu₂, norm_eq hv₂] at hle
  refine ⟨(memLp_two_iff_integrable_sq_norm hu₂.1).mp hu₂, ?_⟩
  have hsq : (∫ x, ‖u x‖ ^ 2) ≤ ∫ x, ‖v x‖ ^ 2 :=
    (Real.sqrt_le_sqrt_iff (integral_nonneg fun _ => sq_nonneg _)).mp hle
  refine hsq.trans ?_
  rw [← integral_const_mul]
  apply integral_mono_ae hvq (hv.norm.const_mul B)
  filter_upwards [hB] with x hx
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

private noncomputable def softClip (M : ℝ) (z : ℂ) : ℂ :=
  (M / (M + ‖z‖)) • z

private theorem softClip_continuous {M : ℝ} (hM : 0 < M) : Continuous (softClip M) :=
  (continuous_const.div (continuous_const.add continuous_norm)
    (fun z => (add_pos_of_pos_of_nonneg hM (norm_nonneg z)).ne')).smul continuous_id

private theorem softClip_bound {M : ℝ} (hM : 0 < M) (z : ℂ) : ‖softClip M z‖ ≤ M := by
  unfold softClip
  have hp : 0 < M + ‖z‖ := by positivity
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg hM.le hp.le), div_mul_eq_mul_div]
  exact (div_le_iff₀ hp).mpr (by nlinarith [sq_nonneg M])

private theorem softClip_error {M : ℝ} (hM : 0 < M) (z : ℂ) :
    ‖z - softClip M z‖ ≤ ‖z‖ ∧ ‖z - softClip M z‖ ≤ ‖z‖ ^ 2 / M := by
  have hp : 0 < M + ‖z‖ := by positivity
  have he : (1 : ℝ) - M / (M + ‖z‖) = ‖z‖ / (M + ‖z‖) := by
    field_simp
    <;> ring
  rw [show z - softClip M z = (1 - M / (M + ‖z‖)) • z by
    rw [softClip, sub_smul, one_smul], he, norm_smul,
    Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hp.le)]
  constructor
  · exact (mul_le_mul_of_nonneg_right
      ((div_le_one hp).mpr (le_add_of_nonneg_left hM.le)) (norm_nonneg _)).trans_eq (one_mul _)
  · rw [div_mul_eq_mul_div, ← pow_two]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hM (le_add_of_nonneg_right (norm_nonneg _))

private theorem softClip_sub_bound {M : ℝ} (hM : 0 < M) (z w : ℂ) :
    ‖softClip M z - softClip M w‖ ≤ 2 * ‖z - w‖ := by
  let A := M + ‖z‖
  let B := M + ‖w‖
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have he : M / A - M / B = (M / A) * ((‖w‖ - ‖z‖) / B) := by
    field_simp [hA.ne', hB.ne']
    simp only [A, B]
    ring
  have hAz : M / A ≤ 1 := (div_le_one hA).mpr (le_add_of_nonneg_right (norm_nonneg _))
  have hBw : ‖w‖ / B ≤ 1 := (div_le_one hB).mpr (le_add_of_nonneg_left hM.le)
  change ‖(M / A) • z - (M / B) • w‖ ≤ _
  rw [show (M / A) • z - (M / B) • w =
    (M / A) • (z - w) + (M / A - M / B) • w by rw [smul_sub, sub_smul]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, he, norm_mul,
    Real.norm_of_nonneg (div_nonneg hM.le hA.le),
    norm_div (‖w‖ - ‖z‖), Real.norm_of_nonneg hB.le]
  have hdiff : ‖‖w‖ - ‖z‖‖ ≤ ‖z - w‖ := by
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact abs_norm_sub_norm_le z w
  have h₁ : M / A * ‖z - w‖ ≤ ‖z - w‖ :=
    mul_le_of_le_one_left (norm_nonneg _) hAz
  have h₂ : (M / A * (‖‖w‖ - ‖z‖‖ / B)) * ‖w‖ ≤ ‖z - w‖ := by
    calc
      _ = (M / A) * (‖w‖ / B) * ‖‖w‖ - ‖z‖‖ := by ring
      _ ≤ 1 * 1 * ‖z - w‖ := by gcongr
      _ = _ := by ring
  linarith

private theorem softClip_norm_le {M : ℝ} (hM : 0 < M) (z : ℂ) : ‖softClip M z‖ ≤ ‖z‖ := by
  have hpos : 0 < M + ‖z‖ := by positivity
  rw [softClip, norm_smul, Real.norm_of_nonneg (div_nonneg hM.le hpos.le)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((div_le_one hpos).mpr (le_add_of_nonneg_right (norm_nonneg _)))

private theorem softClip_pair_tendsto {n : ℕ} {g : Euclidean n → ℂ} (hg : Integrable g)
    (φ : SchwartzMap (Euclidean n) ℂ) {M : ℕ → ℝ}
    (hM : ∀ k, 0 < M k) (hMt : Tendsto M atTop atTop) :
    Tendsto (fun k => ∫ x, softClip (M k) (g x) * φ x) atTop (𝓝 (∫ x, g x * φ x)) := by
  let P := SchwartzMap.seminorm ℝ 0 0 φ
  have hφ (x : Euclidean n) : ‖φ x‖ ≤ P := SchwartzMap.norm_le_seminorm ℝ φ x
  refine tendsto_integral_of_dominated_convergence (fun x => P * ‖g x‖)
    (fun k => ((softClip_continuous (hM k)).comp_aestronglyMeasurable hg.1).mul
      φ.continuous.aestronglyMeasurable) (hg.norm.const_mul P)
    (fun k => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · rw [norm_mul, mul_comm P]
    gcongr
    · exact softClip_norm_le (hM k) _
    · exact hφ x
  · apply Tendsto.mul_const
    rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hMt.const_div_atTop (‖g x‖ ^ 2)) (fun _ => norm_nonneg _) (fun k => ?_)
    rw [norm_sub_rev]
    exact (softClip_error (hM k) _).2

private theorem heat_pair_clip_estimate {n : ℕ} (j : Fin n) (k : ℕ)
    {v b : Euclidean n → ℂ} (hv : Integrable v) (hb : Integrable b) {B M : ℝ}
    (hB : ∀ᵐ x ∂volume, ‖v x‖ ≤ B) (hM : 0 < M)
    (φ : SchwartzMap (Euclidean n) ℂ) (E : Set (Euclidean n))
    (hE : MeasurableSet E) (hEfin : volume E ≠ ∞)
    (hcap : ∀ a > 0, IntegrableOn (capComplex j a ⋆[ContinuousLinearMap.mul ℂ ℂ] b) Eᶜ) :
    let P := SchwartzMap.seminorm ℝ 0 0 φ
    let R : ℝ := (k : ℝ) + 1
    let a : ℝ := R⁻¹
    let u := heatKernel j k ⋆[ContinuousLinearMap.mul ℂ ℂ] (v + b)
    let T := capComplex j a ⋆[ContinuousLinearMap.mul ℂ ℂ] b
    let Q := rescaledKernel (heatCapCorrection j) a ⋆[ContinuousLinearMap.mul ℂ ℂ] b
    let tail := (2 * R⁻¹ ^ n / (n : ℝ)) * ∫ x, ‖b x‖
    ‖(∫ x, u x * φ x) - ∫ x, softClip M (u x) * φ x‖ ≤
      (∫ x, ‖b x‖) * (∫ y, ‖(𝓕⁻ φ) y‖) +
      P * (B * (∫ x, ‖v x‖) / M) +
      (2 * M * P * volume.real E + 2 * P * (∫ x in Eᶜ, ‖T x‖) +
        (2 * P * (∫ x, ‖Q x‖) + 2 * tail * (∫ x, ‖φ x‖))) := by
  intro P R a u T Q tail
  let w := heatKernel j k ⋆[ContinuousLinearMap.mul ℂ ℂ] v
  let z := heatKernel j k ⋆[ContinuousLinearMap.mul ℂ ℂ] b
  let p (F : Euclidean n → ℂ) := ∫ x, F x * φ x
  let clip (F : Euclidean n → ℂ) := softClip M ∘ F
  have hR : 0 < R := by dsimp [R]; positivity
  have ha : 0 < a := inv_pos.mpr hR
  have hK := (heatKernel_fourier j).1 k
  have hu : Integrable u := hK.integrable_convolution _ (hv.add hb)
  have hw : Integrable w := hK.integrable_convolution _ hv
  have hz : Integrable z := hK.integrable_convolution _ hb
  have hQ : Integrable Q := (rescaledKernel_integrable
    (heatCapCorrection_integrable j) ha.ne').integrable_convolution _ hb
  have hφ (x : Euclidean n) : ‖φ x‖ ≤ P := SchwartzMap.norm_le_seminorm ℝ φ x
  have hP : 0 ≤ P := (norm_nonneg (φ 0)).trans (hφ 0)
  have hp {F : Euclidean n → ℂ} (hF : Integrable F) :
      Integrable (fun x => F x * φ x) :=
    hF.mul_bdd φ.continuous.aestronglyMeasurable (Eventually.of_forall hφ)
  have hpc {F : Euclidean n → ℂ} (hF : Integrable F) :
      Integrable (fun x => clip F x * φ x) :=
    φ.integrable.bdd_mul ((softClip_continuous hM).comp_aestronglyMeasurable hF.1)
      (Eventually.of_forall fun _ => softClip_bound hM _)
  have hsplit : p u = p w + p z := by
    dsimp only [p]
    rw [← integral_add (hp hw) (hp hz)]
    apply integral_congr_ae
    filter_upwards [heatConv_add j k hv hb] with x hx
    change u x = w x + z x at hx
    simp [hx, add_mul]
  have hsq := heatConv_sq_bound j k hv hB
  have hgood : ‖p w - p (clip w)‖ ≤ P * (B * (∫ x, ‖v x‖) / M) := by
    calc
      _ = ‖∫ x, (w x - softClip M (w x)) * φ x‖ := by
        congr 1
        simpa only [p, clip, Function.comp_apply, sub_mul] using
          (integral_sub (hp hw) (hpc hw)).symm
      _ ≤ ∫ x, (P / M) * ‖w x‖ ^ 2 := by
        apply norm_integral_le_of_norm_le (hsq.1.const_mul _)
        refine Eventually.of_forall fun x => ?_
        rw [norm_mul]
        calc
          _ ≤ (‖w x‖ ^ 2 / M) * P :=
            mul_le_mul (softClip_error hM _).2 (hφ x) (norm_nonneg _) (by positivity)
          _ = _ := by ring
      _ ≤ _ := by
        rw [integral_const_mul]
        calc
          _ ≤ (P / M) * (B * ∫ x, ‖v x‖) :=
            mul_le_mul_of_nonneg_left hsq.2 (div_nonneg hP hM.le)
          _ = _ := by ring
  -- On the enlarged balls use boundedness of the clip. Outside use its Lipschitz bound.
  have hclip : ‖p (clip w) - p (clip u)‖ ≤
      2 * M * P * volume.real E + 2 * P * (∫ x in Eᶜ, ‖T x‖) +
        (2 * P * (∫ x, ‖Q x‖) + 2 * tail * (∫ x, ‖φ x‖)) := by
    let A := E.indicator (fun _ => 2 * M * P)
    let D := Eᶜ.indicator (fun x => 2 * P * ‖T x‖)
    let F (x : Euclidean n) := 2 * P * ‖Q x‖ + 2 * tail * ‖φ x‖
    have hA : Integrable A := (integrableOn_const hEfin).integrable_indicator hE
    have hDon : IntegrableOn (fun x => 2 * P * ‖T x‖) Eᶜ :=
      (hcap a ha).norm.const_mul _
    have hD : Integrable D := hDon.integrable_indicator hE.compl
    have hF : Integrable F := (hQ.norm.const_mul _).add (φ.integrable.norm.const_mul _)
    rw [show p (clip w) - p (clip u) = ∫ x, (softClip M (w x) - softClip M (u x)) * φ x by
      simpa only [p, clip, Function.comp_apply, sub_mul] using
        (integral_sub (hpc hw) (hpc hu)).symm]
    calc
      _ ≤ ∫ x, A x + D x + F x := by
        apply norm_integral_le_of_norm_le ((hA.add hD).add hF)
        filter_upwards [heatConv_add j k hv hb, heatConv_cap_comparison j k hb] with x hxu hxz
        change u x = w x + z x at hxu
        change z x = T x + Q x - (lowerHeat j R ⋆[ContinuousLinearMap.mul ℂ ℂ] b) x at hxz
        have ht := boundedKernel_conv_bound (lowerHeat_bound j hR) hb x
        change ‖(lowerHeat j R ⋆[ContinuousLinearMap.mul ℂ ℂ] b) x‖ ≤ tail at ht
        have hFn : 0 ≤ F x := by unfold F; positivity
        change ‖(softClip M (w x) - softClip M (u x)) * φ x‖ ≤ A x + D x + F x
        rw [norm_mul]
        by_cases hx : x ∈ E
        · simp only [A, D, indicator_of_mem hx, indicator_of_notMem (show x ∉ Eᶜ from fun h => h hx),
            add_zero]
          have hd := (norm_sub_le (softClip M (w x)) (softClip M (u x))).trans
            (add_le_add (softClip_bound hM _) (softClip_bound hM _))
          have he := mul_le_mul hd (hφ x) (norm_nonneg _) (show 0 ≤ M + M by positivity)
          nlinarith only [he, hFn]
        · simp only [A, D, indicator_of_notMem hx, indicator_of_mem (mem_compl hx), zero_add]
          have hzle : ‖z x‖ ≤ ‖T x‖ + ‖Q x‖ + tail := by
            rw [hxz]
            exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) ht)
          have hd := softClip_sub_bound hM (w x) (u x)
          have he : w x - u x = -z x := by rw [hxu]; abel
          rw [he, norm_neg] at hd
          calc
            _ ≤ (2 * (‖T x‖ + ‖Q x‖ + tail)) * ‖φ x‖ :=
              mul_le_mul_of_nonneg_right (hd.trans (by gcongr)) (norm_nonneg _)
            _ = (2 * ‖T x‖) * ‖φ x‖ + (2 * ‖Q x‖) * ‖φ x‖ +
                2 * tail * ‖φ x‖ := by ring
            _ ≤ _ := by
              have hT' := mul_le_mul_of_nonneg_left (hφ x) (by positivity : 0 ≤ 2 * ‖T x‖)
              have hQ' := mul_le_mul_of_nonneg_left (hφ x) (by positivity : 0 ≤ 2 * ‖Q x‖)
              nlinarith only [hT', hQ']
      _ = ((∫ x, A x) + ∫ x, D x) + ∫ x, F x := by
        exact (integral_add (hA.add hD) hF).trans
          (congrArg (fun r => r + ∫ x, F x) (integral_add hA hD))
      _ = _ := by
        have hAi : (∫ x, A x) = 2 * M * P * volume.real E := by
          dsimp only [A]
          rw [integral_indicator_const _ hE, smul_eq_mul]
          ring
        have hDi : (∫ x, D x) = 2 * P * (∫ x in Eᶜ, ‖T x‖) := by
          dsimp only [D]
          rw [integral_indicator hE.compl, integral_const_mul]
        have hFi : (∫ x, F x) = 2 * P * (∫ x, ‖Q x‖) + 2 * tail * (∫ x, ‖φ x‖) := by
          dsimp only [F]
          rw [integral_add (hQ.norm.const_mul (2 * P)) (φ.integrable.norm.const_mul (2 * tail))]
          simp_rw [integral_const_mul]
        rw [hAi, hDi, hFi]
  change ‖p u - p (clip u)‖ ≤ _
  rw [hsplit, show p w + p z - p (clip u) =
    p z + (p w - p (clip w)) + (p (clip w) - p (clip u)) by abel]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (heatKernel_pair_bound j k hb φ) hgood)) hclip)

private theorem heatKernel_pair_limit {n : ℕ} {j : Fin n} {f g : Euclidean n → ℂ}
    (hf : Integrable f) (hg : Integrable g) (h : IsRieszTransform j f g)
    (φ : SchwartzMap (Euclidean n) ℂ) :
    Tendsto (fun k => ∫ x, (heatKernel j k ⋆[ContinuousLinearMap.mul ℂ ℂ] f) x * φ x)
      atTop (𝓝 (∫ x, g x * φ x)) := by
  let U (k : ℕ) := heatKernel j k ⋆[ContinuousLinearMap.mul ℂ ℂ] f
  have hUi (k : ℕ) : Integrable (U k) :=
    ((heatKernel_fourier j).1 k).integrable_convolution _ hf
  let F := hf.aestronglyMeasurable.mk f
  have hF : StronglyMeasurable F := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hFi : Integrable F := hf.congr hf.aestronglyMeasurable.ae_eq_mk
  let L (m : ℕ) : ℝ := (m : ℝ) + 1
  have hL (m : ℕ) : 0 < L m := by dsimp [L]; positivity
  have hLt : Tendsto L atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  let v (m : ℕ) := {x : Euclidean n | L m < ‖F x‖}.indicator F
  have hv (m : ℕ) : Integrable (v m) := hFi.integrableOn.integrable_indicator
    (measurableSet_lt measurable_const hF.measurable.norm)
  let mass (m : ℕ) := ∫ x, ‖v m x‖
  let total := ∫ x, ‖f x‖
  have htotal : 0 ≤ total := integral_nonneg fun _ => norm_nonneg _
  have hvn (m : ℕ) (x : Euclidean n) : ‖v m x‖ ≤ ‖F x‖ := by
    by_cases h : L m < ‖F x‖ <;> simp [v, h]
  have hmass (m : ℕ) : mass m ≤ total := by
    have he : (∫ x, ‖F x‖) = total :=
      integral_congr_ae (hf.aestronglyMeasurable.ae_eq_mk.symm.mono fun x hx => congrArg norm hx)
    rw [← he]
    exact integral_mono_ae (hv m).norm hFi.norm (Eventually.of_forall (hvn m))
  have hmasst : Tendsto mass atTop (𝓝 0) := by
    rw [← integral_zero (α := Euclidean n) (μ := volume) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖F x‖)
      (fun m => (hv m).norm.1) hFi.norm (fun m => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hvn m x
    · apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_atTop.1 hLt ‖F x‖] with m hm
      simp [v, not_lt_of_ge hm]
  let P := SchwartzMap.seminorm ℝ 0 0 φ
  have hP : 0 ≤ P := (norm_nonneg (φ 0)).trans (SchwartzMap.norm_le_seminorm ℝ φ 0)
  let Z := ∫ y, ‖(𝓕⁻ φ) y‖
  let A := ∫ x, ‖φ x‖
  have hZ : 0 ≤ Z := integral_nonneg fun _ => norm_nonneg _
  let B := (2 + (4 : ℝ) ^ n)
  let G := B * (3 * total)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  -- Scale the clipping threshold with the decomposition level to control the good part.
  let H := 1 + 5 * P * G / ε
  have hH : 0 < H := by dsimp [H]; positivity
  have hgood : P * (G / H) < ε / 5 := by
    rw [← mul_div_assoc, div_lt_iff₀ hH]
    have he : ε / 5 * H = ε / 5 + P * G := by dsimp [H]; field_simp
    rw [he]
    linarith
  let M (m : ℕ) := H * L m
  have hM (m : ℕ) : 0 < M m := mul_pos hH (hL m)
  have hMt : Tendsto M atTop atTop := hLt.const_mul_atTop hH
  let D := 2 * Z + 2 * H * P * (8 : ℝ) ^ n + 4 * P * capIntegralConstant n
  have hDt : Tendsto (fun m => D * mass m) atTop (𝓝 0) := by
    simpa only [mul_zero] using hmasst.const_mul D
  have hgcl := softClip_pair_tendsto hg φ hM hMt
  obtain ⟨m, hmD, hmg⟩ := ((hDt.eventually_lt_const (show 0 < ε / 5 by positivity)).and
    (Metric.tendsto_nhds.mp hgcl (ε / 5) (by positivity))).exists
  obtain ⟨b, E, hb, hE, hbn, hEvol, hbounded, hcap⟩ := cap_decomposition j (hv m) (hL m)
  let w := f - b
  have hw : Integrable w := hf.sub hb
  have hwb : w + b = f := sub_add_cancel f b
  have hwbdd : ∀ᵐ x ∂volume, ‖w x‖ ≤ B * L m := by
    filter_upwards [hbounded, hf.aestronglyMeasurable.ae_eq_mk] with x hx he
    have hcut : ‖f x - v m x‖ ≤ L m := by
      rw [he]
      change ‖F x - v m x‖ ≤ L m
      by_cases hx : L m < ‖F x‖
      · simpa only [v, indicator_of_mem (show x ∈ {y | L m < ‖F y‖} from hx),
          sub_self, norm_zero] using (hL m).le
      · simpa only [v, indicator_of_notMem (show x ∉ {y | L m < ‖F y‖} from hx),
          sub_zero] using le_of_not_gt hx
    have htri : ‖w x‖ ≤ ‖f x - v m x‖ + ‖v m x - b x‖ := by
      rw [show w x = f x - v m x + (v m x - b x) from by dsimp [w]; abel]
      exact norm_add_le _ _
    dsimp only [B]
    nlinarith only [htri, hcut, hx]
  have hwn : (∫ x, ‖w x‖) ≤ 3 * total := by
    calc
      _ ≤ ∫ x, ‖f x‖ + ‖b x‖ :=
        integral_mono_ae hw.norm (hf.norm.add hb.norm)
          (Eventually.of_forall fun x => norm_sub_le _ _)
      _ = total + ∫ x, ‖b x‖ := integral_add hf.norm hb.norm
      _ ≤ _ := by linarith only [hbn, hmass m]
  have hEfin : volume E ≠ ∞ := (hEvol.trans_lt ENNReal.ofReal_lt_top).ne
  have hEreal : volume.real E ≤ 8 ^ n / L m * mass m := by
    have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hEvol
    change volume.real E ≤ (ENNReal.ofReal (8 ^ n / L m * mass m)).toReal at he
    have hm : 0 ≤ mass m := integral_nonneg fun _ => norm_nonneg _
    rwa [ENNReal.toReal_ofReal (by positivity : 0 ≤ 8 ^ n / L m * mass m)] at he
  let a (k : ℕ) := (L k)⁻¹
  have ha (k : ℕ) : 0 < a k := inv_pos.mpr (hL k)
  have halim : Tendsto a atTop (𝓝 0) := hLt.inv_tendsto_atTop
  let Q (k : ℕ) := rescaledKernel (heatCapCorrection j) (a k) ⋆[ContinuousLinearMap.mul ℂ ℂ] b
  let tail (k : ℕ) := (2 * (a k) ^ n / (n : ℝ)) * ∫ x, ‖b x‖
  have hQlim : Tendsto (fun k => ∫ x, ‖Q k x‖) atTop (𝓝 0) :=
    rescaledKernel_conv_tendsto (heatCapCorrection_integrable j) (heatCapCorrection_zero j) hb ha halim
  have htail : Tendsto tail atTop (𝓝 0) := by
    simpa [tail, zero_pow (Nat.ne_zero_of_lt j.isLt)] using
      (((halim.pow n).const_mul 2).div_const (n : ℝ)).mul_const (∫ x, ‖b x‖)
  have hcor : Tendsto (fun k => 2 * P * (∫ x, ‖Q k x‖) + 2 * tail k * A) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul, add_zero] using
      (hQlim.const_mul (2 * P)).add ((htail.const_mul 2).mul_const A)
  have hclip := bounded_pair_tendsto_of_tendstoInMeasure
    (fun k => (hUi k).1) φ.integrable (heatKernel_tendstoInMeasure hf h)
    (softClip_continuous (hM m)) (softClip_bound (hM m))
  dsimp only [U] at hUi
  filter_upwards [hcor.eventually_lt_const (show 0 < ε / 5 by positivity),
    Metric.tendsto_nhds.mp hclip (ε / 5) (by positivity)] with k hkc hkl
  have hest := heat_pair_clip_estimate j k hw hb hwbdd (hM m) φ E hE hEfin
    (fun a ha => (hcap a ha).1)
  dsimp only at hest
  rw [hwb] at hest
  have he₁ : (∫ x, ‖b x‖) * Z ≤ 2 * mass m * Z :=
    mul_le_mul_of_nonneg_right hbn hZ
  have he₂ : P * ((B * L m) * (∫ x, ‖w x‖) / M m) ≤ P * (G / H) := by
    calc
      _ ≤ P * ((B * L m) * (3 * total) / M m) := by gcongr
      _ = _ := by dsimp [M, G]; field_simp [(hL m).ne', hH.ne']
  have he₃ : 2 * M m * P * volume.real E ≤ (2 * H * P * (8 : ℝ) ^ n) * mass m := by
    calc
      _ ≤ 2 * M m * P * (8 ^ n / L m * mass m) := by gcongr
      _ = _ := by dsimp [M]; field_simp [(hL m).ne']
  have he₄ : (2 * P) * (∫ x in Eᶜ,
      ‖(capComplex j (a k) ⋆[ContinuousLinearMap.mul ℂ ℂ] b) x‖) ≤
      (4 * P * capIntegralConstant n) * mass m := by
    calc
      _ ≤ (2 * P) * (capIntegralConstant n * (2 * mass m)) := by
        exact mul_le_mul_of_nonneg_left (hcap (a k) (ha k)).2 (by positivity)
      _ = _ := by ring
  let p (u : Euclidean n → ℂ) := ∫ x, u x * φ x
  let clip (u : Euclidean n → ℂ) := softClip (M m) ∘ u
  have hp₁ : dist (p (U k)) (p (clip (U k))) < 3 * (ε / 5) := by
    rw [dist_eq_norm]
    change ‖p (U k) - p (clip (U k))‖ ≤
      (∫ x, ‖b x‖) * Z + P * ((B * L m) * (∫ x, ‖w x‖) / M m) +
      (2 * M m * P * volume.real E +
        2 * P * (∫ x in Eᶜ, ‖(capComplex j (a k) ⋆[ContinuousLinearMap.mul ℂ ℂ] b) x‖) +
        (2 * P * (∫ x, ‖Q k x‖) + 2 * tail k * A)) at hest
    dsimp only [D] at hmD
    nlinarith only [hest, he₁, he₂, he₃, he₄, hgood, hmD, hkc]
  change dist (p (U k)) (p g) < ε
  change dist (p (clip (U k))) (p (clip g)) < ε / 5 at hkl
  change dist (p (clip g)) (p g) < ε / 5 at hmg
  have hd := (dist_triangle (p (U k)) (p (clip (U k))) (p g)).trans
    (add_le_add (le_refl (dist (p (U k)) (p (clip (U k)))))
      (dist_triangle (p (clip (U k))) (p (clip g)) (p g)))
  linarith only [hd, hp₁, hkl, hmg]

theorem OMA.solution : type_of% @OMA.S_mo_264284.main := by
  intro n j f g hf hg h ξ hξ
  obtain ⟨hK, hKbound, hKlim⟩ := heatKernel_fourier j
  let u : ℕ → Euclidean n → ℂ := fun k => heatKernel j k ⋆[ContinuousLinearMap.mul ℂ ℂ] f
  have hu (k : ℕ) : Integrable (u k) :=
    (hK k).integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hf
  have hfu (k : ℕ) (y : Euclidean n) :
      𝓕 (u k) y = 𝓕 (heatKernel j k) y * 𝓕 f y :=
    Real.fourier_mul_convolution_eq (hK k) hf y
  have hcont {v : Euclidean n → ℂ} (hv : Integrable v) : Continuous (𝓕 v) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hv
  have hbound (y : Euclidean n) : ‖𝓕 f y‖ ≤ ∫ x, ‖f x‖ :=
    VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
  have hpair (φ : SchwartzMap (Euclidean n) ℂ) :
      (∫ y, 𝓕 g y * φ y) = ∫ y, (symbol j y * 𝓕 f y) * φ y := by
    apply tendsto_nhds_unique (l := atTop) (f := fun k => ∫ y, 𝓕 (u k) y * φ y)
    · simp_rw [fourier_pair hg φ, funext (fun k => fourier_pair (hu k) φ)]
      exact heatKernel_pair_limit hf hg h (𝓕 φ)
    · refine tendsto_integral_of_dominated_convergence
        (fun y => (∫ x, ‖f x‖) * ‖φ y‖)
        (fun k => ((hcont (hu k)).mul φ.continuous).aestronglyMeasurable)
        (φ.integrable.norm.const_mul _) (fun k => Eventually.of_forall fun y => ?_)
        (Eventually.of_forall fun y => ?_)
      · rw [hfu, norm_mul, norm_mul]
        gcongr
        exact (mul_le_mul (hKbound k y) (hbound y) (norm_nonneg _) zero_le_one).trans_eq
          (one_mul _)
      · simp only [hfu]
        exact ((hKlim y).mul_const (𝓕 f y)).mul_const (φ y)
  have hsymMeas : Measurable (symbol j : Euclidean n → ℂ) := by
    unfold symbol
    fun_prop
  have hsymBound (y : Euclidean n) : ‖symbol j y‖ ≤ 1 :=
    le_of_tendsto' ((hKlim y).norm) (fun k => hKbound k y)
  have hloc : LocallyIntegrable (fun y => symbol j y * 𝓕 f y) volume := by
    apply (locallyIntegrable_const (μ := volume) (∫ x, ‖f x‖)).mono
      ((hsymMeas.mul (hcont hf).measurable).aestronglyMeasurable)
    exact Eventually.of_forall fun y => by
      change ‖symbol j y * 𝓕 f y‖ ≤ ‖∫ x, ‖f x‖‖
      rw [norm_mul]
      simpa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ ∫ x, ‖f x‖)] using
        mul_le_mul (hsymBound y) (hbound y) (norm_nonneg _) zero_le_one
  have hae : (𝓕 g) =ᵐ[volume] (fun y => symbol j y * 𝓕 f y) := by
    apply ae_eq_of_integral_contDiff_smul_eq (hcont hg).locallyIntegrable hloc
    intro v hv hvc
    have ht : HasCompactSupport (Complex.ofRealCLM ∘ v) := hvc.comp_left rfl
    have hd := (Complex.ofRealCLM.contDiff.comp hv)
    simpa [Complex.real_smul, mul_comm] using hpair (ht.toSchwartzMap hd)
  have hsymC : ContinuousOn (symbol j) ({0} : Set (Euclidean n))ᶜ := by
    unfold symbol
    apply continuousOn_const.mul
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    exact (by fun_prop : Continuous fun y : Euclidean n => y.ofLp j).continuousOn.div
      continuous_norm.continuousOn (fun y hy => norm_ne_zero_iff.mpr hy)
  exact Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hae) isClosed_singleton.isOpen_compl
    (hcont hg).continuousOn (hsymC.mul (hcont hf).continuousOn) hξ
