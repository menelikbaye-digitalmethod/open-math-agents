import OMAStatements.S_mo_317238

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace OMA.S_mo_317238

private noncomputable def incrementMoment (a : ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.rpow |Real.exp ((p.1 + p.2) ^ 3) - Real.exp (p.1 ^ 3)| a)

private theorem measurable_incrementMoment {a : ℝ} (ha : 0 < a) :
    Measurable (incrementMoment a) := by
  unfold incrementMoment
  exact ENNReal.measurable_ofReal.comp
    ((Real.continuous_rpow_const ha.le).measurable.comp (by fun_prop))

private theorem exp_increment_lower {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 0) (hy : 4 ≤ y) :
    (1 / 2 : ℝ) * Real.exp ((y / 2) ^ 3) ≤
      |Real.exp ((x + y) ^ 3) - Real.exp (x ^ 3)| := by
  have hx_cube : x ^ 3 ≤ 0 := by
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hx.2 (sq_nonneg x)]
  have hsmall : Real.exp (x ^ 3) ≤ 1 := Real.exp_le_one_iff.2 hx_cube
  have hhalf : 0 ≤ y / 2 := by linarith
  have hlarge : Real.exp ((y / 2) ^ 3) ≤ Real.exp ((x + y) ^ 3) := by
    apply Real.exp_le_exp.mpr
    exact pow_le_pow_left₀ hhalf (by linarith [hx.1]) 3
  have htwo : 2 ≤ Real.exp ((y / 2) ^ 3) := by
    have hcube : (1 : ℝ) ≤ (y / 2) ^ 3 := by
      simpa using pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num)
        (show (1 : ℝ) ≤ y / 2 by linarith) 3
    linarith [Real.add_one_le_exp ((y / 2) ^ 3)]
  exact (show (1 / 2 : ℝ) * Real.exp ((y / 2) ^ 3) ≤
    Real.exp ((x + y) ^ 3) - Real.exp (x ^ 3) by linarith).trans (le_abs_self _)

private theorem gaussian_increment_integral {a : ℝ} (ha : 0 < a) {v : ℝ≥0} (hv : v ≠ 0)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 0) :
    (∫⁻ y, incrementMoment a (x, y) ∂gaussianReal 0 v) = ∞ := by
  let c : ℝ := (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * (1 / 2 : ℝ) ^ a
  have hv_pos : 0 < (v : ℝ) := by exact_mod_cast (pos_of_ne_zero hv)
  have hc : 0 < c := by dsimp [c]; positivity
  -- On this ray the cubic growth cancels the Gaussian density penalty.
  let R : ℝ := max 4 (8 / a * (1 / (2 * (v : ℝ))))
  have hbound (y : ℝ) (hy : y ∈ Ici R) :
      ENNReal.ofReal c ≤ gaussianPDF 0 v y * incrementMoment a (x, y) := by
    have hy4 : 4 ≤ y := (le_max_left _ _).trans hy
    have hy_threshold : 8 / a * (1 / (2 * (v : ℝ))) ≤ y :=
      (le_max_right _ _).trans hy
    have hy_mul : 1 / (2 * (v : ℝ)) ≤ y * (a / 8) := by
      have h := mul_le_mul_of_nonneg_right hy_threshold (show 0 ≤ a / 8 by positivity)
      have hcancel : (8 / a * (1 / (2 * (v : ℝ)))) * (a / 8) =
          1 / (2 * (v : ℝ)) := by field_simp [ha.ne', hv_pos.ne']
      rwa [hcancel] at h
    have hexp : 0 ≤ -y ^ 2 / (2 * (v : ℝ)) + (y / 2) ^ 3 * a := by
      have h := mul_le_mul_of_nonneg_left hy_mul (sq_nonneg y)
      calc
        0 ≤ y ^ 2 * (y * (a / 8)) - y ^ 2 * (1 / (2 * (v : ℝ))) := sub_nonneg.mpr h
        _ = _ := by ring
    have hlower := Real.rpow_le_rpow (by positivity : 0 ≤ (1 / 2 : ℝ) * Real.exp ((y / 2) ^ 3))
      (exp_increment_lower hx hy4) ha.le
    have hpdf : 0 ≤ gaussianPDFReal 0 v y := gaussianPDFReal_nonneg 0 v y
    unfold gaussianPDF incrementMoment
    rw [← ENNReal.ofReal_mul hpdf]
    apply ENNReal.ofReal_le_ofReal
    calc
      c ≤ c * Real.exp (-y ^ 2 / (2 * (v : ℝ)) + (y / 2) ^ 3 * a) := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.2 hexp) hc.le
      _ = gaussianPDFReal 0 v y *
          ((1 / 2 : ℝ) * Real.exp ((y / 2) ^ 3)) ^ a := by
        rw [Real.exp_add, gaussianPDFReal, sub_zero,
          Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul]
        dsimp [c]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlower hpdf
  have hmeas : Measurable (fun y : ℝ ↦ incrementMoment a (x, y)) :=
    (measurable_incrementMoment ha).comp (measurable_const.prodMk measurable_id)
  rw [gaussianReal_of_var_ne_zero 0 hv,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 v) hmeas]
  apply top_unique
  calc
    ∞ = ∫⁻ _ in Ici R, ENNReal.ofReal c := by
      rw [setLIntegral_const, Real.volume_Ici, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']
    _ ≤ ∫⁻ y in Ici R, (gaussianPDF 0 v * fun y ↦ incrementMoment a (x, y)) y :=
      setLIntegral_mono' measurableSet_Ici hbound
    _ ≤ _ := setLIntegral_le_lintegral _ _

private theorem gaussian_interval_ne_zero (s : ℝ≥0) :
    gaussianReal 0 s (Icc (-1 : ℝ) 0) ≠ 0 := by
  by_cases hs : s = 0
  · simp [hs, measurableSet_Icc]
  · intro h
    have hvol := (gaussianReal_absolutelyContinuous' 0 hs) h
    simp [Real.volume_Icc] at hvol

private theorem ordered_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    {s t : ℝ≥0} (hst : s < t) {a : ℝ} (ha : 0 < a) :
    (∫⁻ ω, ENNReal.ofReal
      (Real.rpow |Real.exp (W t ω ^ 3) - Real.exp (W s ω ^ 3)| a) ∂P) = ∞ := by
  have htime : s + (t - s) = t := add_tsub_cancel_of_le hst.le
  have hv : t - s ≠ 0 := (tsub_pos_of_lt hst).ne'
  have hinc : HasLaw (fun ω ↦ W t ω - W s ω) (gaussianReal 0 (t - s)) P := by
    simpa only [htime] using (hW.shift s).hasLaw_eval (t - s)
  -- Evaluate the two independent processes at the time difference and the earlier time.
  have hind : IndepFun (fun ω ↦ W s ω) (fun ω ↦ W t ω - W s ω) P := by
    simpa only [Function.comp_def, htime] using
      ((hW.indepFun_shift s).comp (measurable_pi_apply (t - s))
        (measurable_pi_apply (⟨s, by simp⟩ : Iic s))).symm
  have hpair := hind.hasLaw_prod (hW.hasLaw_eval s) hinc
  calc
    _ = ∫⁻ ω, incrementMoment a (W s ω, W t ω - W s ω) ∂P := by
      simp only [incrementMoment, add_sub_cancel]
    _ = ∫⁻ p, incrementMoment a p ∂(gaussianReal 0 s).prod (gaussianReal 0 (t - s)) :=
      hpair.lintegral_comp (measurable_incrementMoment ha).aemeasurable
    _ = ∞ := by
      rw [lintegral_prod _ (measurable_incrementMoment ha).aemeasurable]
      apply top_unique
      calc
        ∞ = ∫⁻ _ in Icc (-1 : ℝ) 0, (∞ : ℝ≥0∞) ∂gaussianReal 0 s := by
          rw [setLIntegral_const, ENNReal.top_mul (gaussian_interval_ne_zero s)]
        _ ≤ ∫⁻ x in Icc (-1 : ℝ) 0,
            (∫⁻ y, incrementMoment a (x, y) ∂gaussianReal 0 (t - s)) ∂gaussianReal 0 s := by
          apply setLIntegral_mono' measurableSet_Icc
          intro x hx
          rw [gaussian_increment_integral ha hv hx]
        _ ≤ _ := setLIntegral_le_lintegral _ _

end OMA.S_mo_317238

theorem OMA.solution : type_of% @OMA.S_mo_317238.main := by
  intro Ω _ P _ W hW T s t hs ht hne a ha
  rcases lt_or_gt_of_ne hne with hst | hts
  · exact OMA.S_mo_317238.ordered_moment hW.toIsPreBrownianReal hst ha
  · simpa only [abs_sub_comm (Real.exp (W s _ ^ 3)) (Real.exp (W t _ ^ 3))] using
      OMA.S_mo_317238.ordered_moment hW.toIsPreBrownianReal hts ha
