import OMAStatements.S_mo_393508

open MeasureTheory ProbabilityTheory InformationTheory Set OMA.S_mo_393508
open scoped ENNReal NNReal

private theorem channel_measurable (g : ℝ → ℝ) (hg : Measurable g) :
    Measurable (fun p : ℝ × ℝ => (p.1, g p.1 + p.2)) :=
  measurable_fst.prodMk ((hg.comp measurable_fst).add measurable_snd)

private theorem channel_probability (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : ℝ → ℝ) (hg : Measurable g)
    (v : ℝ≥0) : IsProbabilityMeasure (channelJoint μ g v) :=
  Measure.isProbabilityMeasure_map (channel_measurable g hg).aemeasurable

private theorem output_probability (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : ℝ → ℝ) (hg : Measurable g)
    (v : ℝ≥0) : IsProbabilityMeasure (outputLaw μ g v) := by
  let _ := channel_probability μ g hg v
  exact Measure.isProbabilityMeasure_map measurable_snd.aemeasurable

private theorem pdf_meas (g : ℝ → ℝ) (hg : Measurable g) (v : ℝ≥0) :
    Measurable (fun p : ℝ × ℝ => gaussianPDF (g p.1) v p.2) := by
  exact measurable_uncurry_gaussianPDF.comp (show Measurable
    (fun p : ℝ × ℝ => (g p.1, v, p.2)) from
    (hg.comp measurable_fst).prodMk (measurable_const.prodMk measurable_snd))

private theorem pdf_meas_real (g : ℝ → ℝ) (hg : Measurable g) (v : ℝ≥0) :
    Measurable (fun p : ℝ × ℝ => gaussianPDFReal (g p.1) v p.2) := by
  exact measurable_uncurry_gaussianPDFReal.comp (show Measurable
    (fun p : ℝ × ℝ => (g p.1, v, p.2)) from
    (hg.comp measurable_fst).prodMk (measurable_const.prodMk measurable_snd))

private theorem pdf_bound (x y : ℝ) (v : ℝ≥0) :
    gaussianPDFReal x v y ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by
  rw [gaussianPDFReal]
  calc
    _ ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * 1 := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
      exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    _ = _ := mul_one _

private theorem integrable_pdf_section (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (g : ℝ → ℝ) (hg : Measurable g) (v : ℝ≥0) (y : ℝ) :
    Integrable (fun x => gaussianPDFReal (g x) v y) μ := by
  apply Integrable.mono' (integrable_const ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹))
  · exact ((pdf_meas_real g hg v).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
      exact pdf_bound _ _ _

private theorem density_real (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : ℝ → ℝ)
    (hg : Measurable g) (v : ℝ≥0) (y : ℝ) :
    channelDensity μ g v y = ENNReal.ofReal (∫ x, gaussianPDFReal (g x) v y ∂μ) :=
  (ofReal_integral_eq_lintegral_ofReal (integrable_pdf_section μ g hg v y)
    (Filter.Eventually.of_forall fun _ => gaussianPDFReal_nonneg _ _ _)).symm

private theorem density_meas (μ : Measure ℝ) [SFinite μ] (g : ℝ → ℝ) (hg : Measurable g) (v : ℝ≥0) :
    Measurable (channelDensity μ g v) := (pdf_meas g hg v).lintegral_prod_left'

private theorem joint_withDensity (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (g : ℝ → ℝ) (hg : Measurable g) (v : ℝ≥0) (hv : v ≠ 0) :
    channelJoint μ g v = (μ.prod volume).withDensity (fun p => gaussianPDF (g p.1) v p.2) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hmf : Measurable (fun p : ℝ × ℝ => f (p.1, g p.1 + p.2)) := hf.comp (channel_measurable g hg)
  rw [channelJoint, lintegral_map hf (channel_measurable g hg), lintegral_prod _ hmf.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ (pdf_meas g hg v) hf,
    lintegral_prod _ ((pdf_meas g hg v).mul hf).aemeasurable]
  apply lintegral_congr
  intro x
  have hmx : Measurable (fun y : ℝ => (x,y)) := measurable_const.prodMk measurable_id
  have hfₓ : Measurable (fun y => f (x,y)) := hf.comp hmx
  change (∫⁻ y, (fun z => f (x,z)) (g x + y) ∂gaussianReal 0 v) = _
  rw [← lintegral_map hfₓ (by fun_prop : Measurable (fun n : ℝ => g x + n)),
    gaussianReal_map_const_add, zero_add, gaussianReal_of_var_ne_zero _ hv,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hfₓ]
  rfl

private theorem output_withDensity (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (g : ℝ → ℝ) (hg : Measurable g) (v : ℝ≥0) (hv : v ≠ 0) :
    outputLaw μ g v = (volume : Measure ℝ).withDensity (channelDensity μ g v) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  let k : ℝ × ℝ → ℝ≥0∞ := fun p => gaussianPDF (g p.1) v p.2
  let F : ℝ × ℝ → ℝ≥0∞ := fun p => f p.2
  have hk : Measurable k := pdf_meas g hg v
  have hF : Measurable F := hf.comp measurable_snd
  have hp := density_meas μ g hg v
  have hJ : channelJoint μ g v = (μ.prod volume).withDensity k := joint_withDensity μ g hg v hv
  calc
    (∫⁻ y, f y ∂outputLaw μ g v) = ∫⁻ p, F p ∂channelJoint μ g v :=
      lintegral_map hf measurable_snd
    _ = ∫⁻ p, F p ∂((μ.prod volume).withDensity k) := by rw [hJ]
    _ = ∫⁻ p, k p * F p ∂μ.prod volume :=
      lintegral_withDensity_eq_lintegral_mul _ hk hF
    _ = ∫⁻ y : ℝ, ∫⁻ x : ℝ, k (x,y) * f y ∂μ :=
      lintegral_prod_symm' (ν := (volume : Measure ℝ)) (fun p => k p * F p) (hk.mul hF)
    _ = ∫⁻ y : ℝ, channelDensity μ g v y * f y := by
      apply lintegral_congr
      intro y
      have hky : Measurable (fun x => k (x,y)) := hk.comp (measurable_id.prodMk measurable_const)
      exact lintegral_mul_const (f y) hky
    _ = ∫⁻ y, f y ∂((volume : Measure ℝ).withDensity (channelDensity μ g v)) :=
      (lintegral_withDensity_eq_lintegral_mul _ hp hf).symm

private theorem positive_window (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : ℝ → ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ 0 < μ.real {x | |g x| ≤ R} := by
  let A (n : ℕ) := {x : ℝ | |g x| ≤ n}
  have hU : (⋃ n, A n) = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge |g x|
    exact mem_iUnion.mpr ⟨n, hn⟩
  have hn : μ (⋃ n, A n) ≠ 0 := by simp [hU]
  obtain ⟨n, hn⟩ := exists_measure_pos_of_not_measure_iUnion_null hn
  exact ⟨n, Nat.cast_nonneg _, ENNReal.toReal_pos hn.ne' (measure_ne_top μ _)⟩

private theorem density_has_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : ℝ → ℝ)
    (hg : Measurable g) (v : ℝ≥0) (hv : v ≠ 0) :
    ∃ C R : ℝ, 0 < C ∧ 0 ≤ R ∧
      ∀ y, C * Real.exp (-(y ^ 2 + R ^ 2) / (v : ℝ)) ≤
        (channelDensity μ g v y).toReal ∧
        (channelDensity μ g v y).toReal ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by
  obtain ⟨R, hR, hmass⟩ := positive_window μ g
  let A := {x : ℝ | |g x| ≤ R}
  have hA : MeasurableSet A := measurableSet_le hg.abs measurable_const
  let c := (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹
  have hvp : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c * μ.real A, R, mul_pos hc hmass, hR, fun y => ?_⟩
  rw [density_real μ g hg v y, ENNReal.toReal_ofReal (integral_nonneg (fun _ => gaussianPDFReal_nonneg _ _ _))]
  refine ⟨?_, ?_⟩
  · have hpoint (x) (hx : x ∈ A) :
        c * Real.exp (-(y ^ 2 + R ^ 2) / (v : ℝ)) ≤ gaussianPDFReal (g x) v y := by
      have hsq : (g x) ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs (g x)]
        exact (sq_le_sq₀ (abs_nonneg _) hR).mpr hx
      rw [gaussianPDFReal]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hc.le
      calc
        _ = -(2 * (y ^ 2 + R ^ 2)) / (2 * (v : ℝ)) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right
          (by nlinarith [sq_nonneg (y + g x)]) (by positivity)
    calc
      _ = ∫ _ in A, c * Real.exp (-(y ^ 2 + R ^ 2) / (v : ℝ)) ∂μ := by
        rw [integral_const, smul_eq_mul, Measure.real, Measure.real, Measure.restrict_apply_univ]
        ring
      _ ≤ ∫ x in A, gaussianPDFReal (g x) v y ∂μ :=
        setIntegral_mono_on (integrable_const _) (integrable_pdf_section μ g hg v y).restrict hA hpoint
      _ ≤ ∫ x, gaussianPDFReal (g x) v y ∂μ :=
        setIntegral_le_integral (integrable_pdf_section μ g hg v y)
          (Filter.Eventually.of_forall fun _ => gaussianPDFReal_nonneg _ _ _)
  · calc
      _ ≤ ∫ _ : ℝ, c ∂μ :=
        integral_mono (integrable_pdf_section μ g hg v y) (integrable_const _) (fun x => pdf_bound (g x) y v)
      _ = _ := by simp [Measure.real, c]

private theorem density_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : ℝ → ℝ)
    (hg : Measurable g) (v : ℝ≥0) (hv : v ≠ 0) (y : ℝ) :
    0 < (channelDensity μ g v y).toReal := by
  obtain ⟨C, R, hC, _, h⟩ := density_has_bounds μ g hg v hv
  exact (mul_pos hC (Real.exp_pos _)).trans_le (h y).1

private theorem density_finite (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : ℝ → ℝ)
    (hg : Measurable g) (v : ℝ≥0) (y : ℝ) : channelDensity μ g v y ≠ ∞ := by
  rw [density_real μ g hg v y]
  exact ENNReal.ofReal_ne_top

private theorem gaussian_power_integrable (v : ℝ≥0) (k : ℕ) (hk : k % 2 = 0) :
    Integrable (fun x : ℝ => x ^ k) (gaussianReal 0 v) := by
  have hm := (memLp_id_gaussianReal' (μ := 0) (v := v) (k : ℝ≥0∞) (by simp)).integrable_norm_pow'
  have he (x : ℝ) : ‖(id x : ℝ)‖ ^ k = x ^ k := by
    rw [id_eq, Real.norm_eq_abs]
    obtain ⟨l, hl⟩ : Even k := Nat.even_iff.mpr hk
    rw [hl, ← two_mul, pow_mul, pow_mul, sq_abs]
  simpa only [he] using hm

private theorem output_square_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : ℝ → ℝ)
    (hg : Measurable g) (v : ℝ≥0) (hg₂ : Integrable (fun x => (g x) ^ 2) μ) :
    Integrable (fun y : ℝ => y ^ 2) (outputLaw μ g v) := by
  have hN := gaussian_power_integrable v 2 (by decide)
  have hDom : Integrable (fun p : ℝ × ℝ => 2 * (g p.1) ^ 2 + 2 * p.2 ^ 2)
      (μ.prod (gaussianReal 0 v)) :=
    ((hg₂.comp_fst (gaussianReal 0 v)).const_mul 2).add ((hN.comp_snd μ).const_mul 2)
  have hSum : Measurable (fun p : ℝ × ℝ => (g p.1 + p.2) ^ 2) :=
    ((hg.comp measurable_fst).add measurable_snd).pow_const _
  have hInt : Integrable (fun p : ℝ × ℝ => (g p.1 + p.2) ^ 2) (μ.prod (gaussianReal 0 v)) := by
    apply Integrable.mono' hDom hSum.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun p => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (g p.1 - p.2)])
  have hY : Measurable (fun p : ℝ × ℝ => g p.1 + p.2) :=
    (hg.comp measurable_fst).add measurable_snd
  rw [outputLaw, channelJoint, Measure.map_map measurable_snd (channel_measurable g hg)]
  exact (integrable_map_measure (by fun_prop) hY.aemeasurable).2 hInt

private theorem output_log_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : ℝ → ℝ)
    (hg : Measurable g) (v : ℝ≥0) (hv : v ≠ 0) (hg₂ : Integrable (fun x => (g x) ^ 2) μ) :
    Integrable (fun y => Real.log (channelDensity μ g v y).toReal) (outputLaw μ g v) := by
  let _ := output_probability μ g hg v
  obtain ⟨C, R, hC, hR, hBound⟩ := density_has_bounds μ g hg v hv
  let c := (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹
  have hvp : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hInt : Integrable (fun y : ℝ => |Real.log C| + |Real.log c| + (y ^ 2 + R ^ 2) / (v : ℝ))
      (outputLaw μ g v) := (integrable_const _).add
    (((output_square_integrable μ g hg v hg₂).add (integrable_const _)).div_const _)
  have hm := (density_meas μ g hg v).ennreal_toReal.log
  apply Integrable.mono' hInt hm.aestronglyMeasurable
  refine Filter.Eventually.of_forall fun y => ?_
  have hL : Real.log C - (y ^ 2 + R ^ 2) / (v : ℝ) ≤
      Real.log (channelDensity μ g v y).toReal := by
    have H := Real.log_le_log (mul_pos hC (Real.exp_pos _)) (hBound y).1
    simpa only [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp, neg_div, sub_eq_add_neg] using H
  have hU := Real.log_le_log (density_pos μ g hg v hv y) (hBound y).2
  change Real.log (channelDensity μ g v y).toReal ≤ Real.log c at hU
  rw [Real.norm_eq_abs, abs_le]
  have hQ : 0 ≤ (y ^ 2 + R ^ 2) / (v : ℝ) := by positivity
  exact ⟨by linarith [neg_abs_le (Real.log C), abs_nonneg (Real.log c)],
    by linarith [le_abs_self (Real.log c), abs_nonneg (Real.log C)]⟩

private theorem noise_log_pdf (v : ℝ≥0) (hv : v ≠ 0) (y c : ℝ) :
    Real.log (gaussianPDFReal c v y) =
      -(Real.log (2 * Real.pi * (v : ℝ)) / 2) - (y - c) ^ 2 / (2 * (v : ℝ)) := by
  have hvp : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hpos : 0 < 2 * Real.pi * (v : ℝ) := by positivity
  rw [gaussianPDFReal, Real.log_mul (inv_pos.mpr (Real.sqrt_pos.mpr hpos)).ne'
    (Real.exp_pos _).ne', Real.log_inv, Real.log_sqrt hpos.le, Real.log_exp]
  ring

private theorem noise_entropy (v : ℝ≥0) (hv : v ≠ 0) :
    (∫ y, Real.log (gaussianPDFReal 0 v y) ∂gaussianReal 0 v) =
      -(Real.log (2 * Real.pi * (v : ℝ)) + 1) / 2 := by
  have hvp : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hV := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable] at hV
  simp only [integral_id_gaussianReal, sub_zero] at hV
  simp_rw [noise_log_pdf _ hv, sub_zero]
  have h := (gaussian_power_integrable v 2 (by decide)).div_const (2 * (v : ℝ))
  have he : (∫ y, -(Real.log (2 * Real.pi * (v : ℝ)) / 2) - y ^ 2 / (2 * (v : ℝ))
      ∂gaussianReal 0 v) =
      (∫ _ : ℝ, -(Real.log (2 * Real.pi * (v : ℝ)) / 2) ∂gaussianReal 0 v) -
        ∫ y, y ^ 2 / (2 * (v : ℝ)) ∂gaussianReal 0 v := integral_sub (integrable_const _) h
  rw [he, integral_const, integral_div, hV]
  simp [Measure.real]
  field_simp [hvp.ne']
  ring

private theorem mutual_information_formula (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (g : ℝ → ℝ) (hg : Measurable g) (v : ℝ≥0) (hv : v ≠ 0) (hg₂ : Integrable (fun x => (g x) ^ 2) μ) :
    information μ g v ≠ ∞ ∧ (information μ g v).toReal =
      -(∫ y, Real.log (channelDensity μ g v y).toReal ∂outputLaw μ g v) -
        (Real.log (2 * Real.pi * (v : ℝ)) + 1) / 2 := by
  let J := channelJoint μ g v
  let Y := outputLaw μ g v
  let P := μ.prod Y
  let p := channelDensity μ g v
  let R : ℝ × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (gaussianPDFReal (g z.1) v z.2 / (p z.2).toReal)
  let a : ℝ × ℝ → ℝ := fun z => Real.log (gaussianPDFReal (g z.1) v z.2)
  let b : ℝ → ℝ := fun y => Real.log (p y).toReal
  let _ : IsProbabilityMeasure J := channel_probability μ g hg v
  let _ : IsProbabilityMeasure Y := output_probability μ g hg v
  have hp := density_meas μ g hg v
  have hp₂ : Measurable (fun z : ℝ × ℝ => p z.2) := hp.comp measurable_snd
  have hR : Measurable R := ((pdf_meas_real g hg v).div hp₂.ennreal_toReal).ennreal_ofReal
  have hd : P.withDensity R = J := by
    change (μ.prod (outputLaw μ g v)).withDensity R = _
    rw [output_withDensity μ g hg v hv, prod_withDensity_right hp]
    change ((μ.prod volume).withDensity (fun z => p z.2)).withDensity R = _
    rw [← withDensity_mul _ hp₂ hR]
    change _ = channelJoint μ g v
    rw [joint_withDensity μ g hg v hv]
    congr 1
    funext z
    change p z.2 * R z = _
    calc
      _ = ENNReal.ofReal (p z.2).toReal * R z := by
        rw [ENNReal.ofReal_toReal (density_finite μ g hg v z.2)]
      _ = ENNReal.ofReal ((p z.2).toReal * (gaussianPDFReal (g z.1) v z.2 / (p z.2).toReal)) :=
        (ENNReal.ofReal_mul ENNReal.toReal_nonneg).symm
      _ = _ := by
        rw [mul_comm, div_mul_cancel₀ _ (density_pos μ g hg v hv z.2).ne']
        rfl
  have hac : J ≪ P := hd ▸ withDensity_absolutelyContinuous _ _
  have hrn : J.rnDeriv P =ᵐ[P] R := hd ▸ Measure.rnDeriv_withDensity P hR
  have hll : llr J P =ᵐ[J] fun z => a z - b z.2 := by
    filter_upwards [hac.ae_le hrn] with z hz
    have hpdf : 0 < gaussianPDFReal (g z.1) v z.2 := gaussianPDFReal_pos _ _ _ hv
    have hpy := density_pos μ g hg v hv z.2
    change Real.log (J.rnDeriv P z).toReal = a z - b z.2
    rw [hz]
    change Real.log (ENNReal.ofReal (gaussianPDFReal (g z.1) v z.2 / (p z.2).toReal)).toReal =
      a z - b z.2
    rw [ENNReal.toReal_ofReal (div_nonneg hpdf.le hpy.le), Real.log_div hpdf.ne' hpy.ne']
  let noiseLog : ℝ → ℝ := fun n => Real.log (gaussianPDFReal 0 v n)
  have hn : Integrable noiseLog (gaussianReal 0 v) := by
    simp only [noiseLog, noise_log_pdf _ hv, sub_zero]
    exact (integrable_const _).sub ((gaussian_power_integrable v 2 (by decide)).div_const _)
  have ha : Measurable a := (pdf_meas_real g hg v).log
  have he (z : ℝ × ℝ) : a (z.1, g z.1 + z.2) = noiseLog z.2 := by
    simp [a, noiseLog, noise_log_pdf _ hv, add_sub_cancel_left]
  have hja : Integrable a J := by
    change Integrable a ((μ.prod (gaussianReal 0 v)).map (fun z => (z.1, g z.1 + z.2)))
    apply (integrable_map_measure ha.aestronglyMeasurable (channel_measurable g hg).aemeasurable).2
    change Integrable (fun z : ℝ × ℝ => a (z.1, g z.1 + z.2)) (μ.prod (gaussianReal 0 v))
    simpa only [he] using (hn.comp_snd μ)
  have hImg : (∫ z, a z ∂J) = -(Real.log (2 * Real.pi * (v : ℝ)) + 1) / 2 := by
    change (∫ z, a z ∂((μ.prod (gaussianReal 0 v)).map (fun z => (z.1, g z.1 + z.2)))) = _
    rw [integral_map (channel_measurable g hg).aemeasurable ha.aestronglyMeasurable]
    simp only [he]
    rw [integral_fun_snd, noise_entropy v hv]
    simp [Measure.real]
  have hb : Measurable b := hp.ennreal_toReal.log
  have hYb : Integrable b Y := output_log_integrable μ g hg v hv hg₂
  have hJb : Integrable (fun z : ℝ × ℝ => b z.2) J := hYb.comp_aemeasurable measurable_snd.aemeasurable
  have hJll : Integrable (llr J P) J :=
    (integrable_congr hll).2 (hja.sub hJb)
  refine ⟨klDiv_ne_top hac hJll, ?_⟩
  change (klDiv J P).toReal = _
  rw [toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae hll, integral_sub hja hJb, hImg]
  have heq : (∫ z : ℝ × ℝ, b z.2 ∂J) = ∫ y, b y ∂Y :=
    (integral_map measurable_snd.aemeasurable hb.aestronglyMeasurable).symm
  rw [heq]
  change -(Real.log (2 * Real.pi * (v : ℝ)) + 1) / 2 - (∫ y, b y ∂Y) =
    -(∫ y, b y ∂Y) - (Real.log (2 * Real.pi * (v : ℝ)) + 1) / 2
  ring

private theorem density_of_pushforward (μ : Measure ℝ) (g : ℝ → ℝ) (hg : Measurable g)
    (v : ℝ≥0) : channelDensity (μ.map g) id v = channelDensity μ g v := by
  funext y
  have hm : Measurable (fun x : ℝ => gaussianPDF x v y) := by
    unfold gaussianPDF gaussianPDFReal
    fun_prop
  change (∫⁻ x, gaussianPDF x v y ∂μ.map g) = ∫⁻ x, gaussianPDF (g x) v y ∂μ
  exact lintegral_map (μ := μ) hm hg

private theorem information_of_pushforward (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (g : ℝ → ℝ) (hg : Measurable g) (v : ℝ≥0) (hv : v ≠ 0) (hg₂ : Integrable (fun x => (g x) ^ 2) μ) :
    information μ g v = information (μ.map g) id v := by
  let ν := μ.map g
  let _ : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hg.aemeasurable
  have hν₂ : Integrable (fun x : ℝ => (id x) ^ 2) ν :=
    (integrable_map_measure (by fun_prop) hg.aemeasurable).2 hg₂
  obtain ⟨h₁, hi⟩ := mutual_information_formula μ g hg v hv hg₂
  obtain ⟨h₂, hk⟩ := mutual_information_formula ν id measurable_id v hv hν₂
  have hD : channelDensity ν id v = channelDensity μ g v := density_of_pushforward μ g hg v
  have hY : outputLaw ν id v = outputLaw μ g v := by
    rw [output_withDensity ν id measurable_id v hv, output_withDensity μ g hg v hv, hD]
  apply (ENNReal.toReal_eq_toReal_iff' h₁ h₂).mp
  rw [hi, hk, hD, hY]

private theorem square_atomless (y : ℝ) : (standard.map (fun x : ℝ => x ^ 2)) {y} = 0 := by
  let _ : NullSingletonClass standard := nullSingletonClass_gaussianReal one_ne_zero
  have hm : Measurable (fun x : ℝ => x ^ 2) := by fun_prop
  rw [Measure.map_apply hm (measurableSet_singleton _)]
  have hNull : standard ({Real.sqrt y} ∪ {-Real.sqrt y}) = 0 :=
    measure_union_null (measure_singleton _) (measure_singleton _)
  apply measure_mono_null _ hNull
  intro x hx
  have hxy : x ^ 2 = y := by simpa using hx
  have habs : |x| = Real.sqrt y := by rw [← hxy, Real.sqrt_sq_eq_abs]
  by_cases hx₀ : 0 ≤ x
  · rw [abs_of_nonneg hx₀] at habs
    exact Or.inl habs
  · rw [abs_of_neg (lt_of_not_ge hx₀)] at habs
    apply Or.inr
    change x = -Real.sqrt y
    linarith

private theorem zero_noise :
    information standard (fun x => x ^ 2) 0 = ∞ := by
  let f : ℝ → ℝ := fun x => x ^ 2
  have hf : Measurable f := by fun_prop
  have hfMap : Measurable (fun x : ℝ => (x, f x)) := measurable_id.prodMk hf
  let J := channelJoint standard f 0
  let Y := outputLaw standard f 0
  have hJ : J = standard.map (fun x : ℝ => (x, f x)) := by
    change channelJoint standard f 0 = _
    rw [channelJoint, gaussianReal_zero_var, Measure.prod_dirac, Measure.map_map (channel_measurable f hf) (by fun_prop)]
    simp [Function.comp_def]
  have hY : Y = standard.map f := by
    change J.map Prod.snd = _
    rw [hJ, Measure.map_map measurable_snd hfMap]
    rfl
  let G := {z : ℝ × ℝ | z.2 = f z.1}
  have hG : MeasurableSet G := measurableSet_eq_fun measurable_snd (hf.comp measurable_fst)
  let _ := output_probability standard f hf 0
  have hNull : (standard.prod Y) G = 0 := by
    rw [Measure.prod_apply hG]
    have hsec (x : ℝ) : Prod.mk x ⁻¹' G = {f x} := by ext y; rfl
    calc
      _ = ∫⁻ _ : ℝ, (0 : ℝ≥0∞) ∂standard := lintegral_congr fun x => by
        rw [hsec, hY]
        exact square_atomless (f x)
      _ = _ := lintegral_zero
  have hFull : J G = 1 := by
    rw [hJ, Measure.map_apply hfMap hG]
    have he : (fun x => (x, f x)) ⁻¹' G = univ := eq_univ_of_forall (fun _ => rfl)
    rw [he, measure_univ]
  apply klDiv_of_not_ac
  intro hac
  have h := hac hNull
  exact one_ne_zero (hFull.symm.trans h)

theorem OMA.solution : type_of% @OMA.S_mo_393508.main := by
  refine ⟨?_, zero_noise⟩
  intro v hv
  let f : ℝ → ℝ := fun x => x ^ 2
  have hf : Measurable f := by fun_prop
  have hf₂ : Integrable (fun x => (f x) ^ 2) standard := by
    simpa only [f, ← pow_mul] using gaussian_power_integrable 1 4 (by decide)
  have hden (y : ℝ) : ENNReal.ofReal (outputDensity v y) = channelDensity standard f v y :=
    ENNReal.ofReal_toReal (density_finite standard f hf v y)
  have hOut : outputLaw standard f v = (volume : Measure ℝ).withDensity
      (fun y => ENNReal.ofReal (outputDensity v y)) := by
    rw [output_withDensity standard f hf v hv]
    simp only [hden]
  have hmeas : Measurable (fun y => channelDensity standard f v y) := density_meas standard f hf v
  have hlog := output_log_integrable standard f hf v hv hf₂
  have hfinite : ∀ᵐ y ∂(volume : Measure ℝ), channelDensity standard f v y < ∞ :=
    Filter.Eventually.of_forall (fun y => lt_top_iff_ne_top.mpr (density_finite standard f hf v y))
  have hInt : Integrable (fun y => outputDensity v y * Real.log (outputDensity v y)) volume := by
    rw [output_withDensity standard f hf v hv] at hlog
    exact (integrable_withDensity_iff_integrable_smul' hmeas hfinite).1 hlog
  obtain ⟨hMI, hM⟩ := mutual_information_formula standard f hf v hv hf₂
  change _ ∧ _ ∧ _ ∧ information standard f v ≠ ∞ ∧ _ ∧ _
  refine ⟨hOut, fun y => ⟨density_pos standard f hf v hv y, ?_⟩, hInt, hMI,
    ?_, information_of_pushforward standard f hf v hv hf₂⟩
  · change (channelDensity standard f v y).toReal = _
    rw [density_real standard f hf v y, ENNReal.toReal_ofReal (integral_nonneg (fun _ => gaussianPDFReal_nonneg _ _ _))]
    exact integral_gaussianReal_eq_integral_smul one_ne_zero
  · rw [hM, output_withDensity standard f hf v hv,
      integral_withDensity_eq_integral_toReal_smul hmeas hfinite]
    rfl
