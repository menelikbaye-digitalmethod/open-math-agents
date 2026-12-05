import OMAStatements.S_mo_319018

open OMA.S_mo_319018 MeasureTheory Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319018.main) := by
  classical
  rintro ⟨C, _, h⟩
  let s := Icc (0 : ℝ) 1
  let f : ℝ → ℂ := s.indicator (fun _ => 1)
  have hs : MeasurableSet s := measurableSet_Icc
  have hm : volume s < ⊤ := isCompact_Icc.measure_lt_top
  have hφ : (fun t => young ‖f t‖) = s.indicator (fun _ => (1 : ℝ)) := by
    funext t
    by_cases ht : t ∈ s <;> simp [f, ht, young]
  have hf : Integrable f := (integrable_indicator_iff hs).2 (integrableOn_const hm.ne)
  have hφi : Integrable (fun t => young ‖f t‖) := by
    rw [hφ]; exact (integrable_indicator_iff hs).2 (integrableOn_const hm.ne)
  have hφb : (∫ t, young ‖f t‖) ≤ 1 := by
    rw [hφ, integral_indicator hs]; simp [s, Real.volume_real_Icc_of_le]
  have hline := ((h f hf hφi hφb).2 1 (by norm_num)).1
  let k (x t : ℝ) := ((x : ℂ) + Complex.I - t)⁻¹
  let raw (x : ℝ) := ∫ t in s, k x t
  have hne : (2 * Complex.I * (Real.pi : ℂ)) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (by exact_mod_cast Real.pi_ne_zero)
  have hraw (x : ℝ) : -(2 * Complex.I * Real.pi) * cauchy f (x + Complex.I) = raw x := by
    have he : (fun t : ℝ => f t / ((t : ℂ) - (x + Complex.I))) =
        s.indicator (fun t => -k x t) := by
      funext t
      by_cases ht : t ∈ s
      · simp only [f, indicator_of_mem ht, one_div, k]
        rw [← inv_neg, neg_sub]
      · simp [f, ht]
    unfold cauchy
    rw [he, integral_indicator hs, integral_neg]
    dsimp [raw]
    field_simp
  have hr : Integrable raw := by
    have ht := hline.const_mul (-(2 * Complex.I * (Real.pi : ℂ)))
    simpa only [Complex.ofReal_one, one_mul, hraw] using ht
  have point (x : ℝ) (hx : 2 < x) : x⁻¹ ≤ 4 * ‖raw x‖ := by
    have hcont : Continuous (k x) := by
      apply Continuous.inv₀ (by fun_prop : Continuous (fun t : ℝ => (x : ℂ) + Complex.I - t))
      intro t he
      have hi := congrArg Complex.im he
      simp at hi
    have low (t : ℝ) (ht : t ∈ s) : (4*x)⁻¹ ≤ (k x t).re := by
      obtain ⟨ht₀, ht₁⟩ := ht
      simp [k, Complex.inv_re, Complex.normSq_apply]
      rw [← mul_inv_rev, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by nlinarith [sq_nonneg (x-t)])]
      nlinarith [mul_nonneg (sub_nonneg.mpr (show t ≤ x by linarith)) ht₀,
        mul_nonneg (show 0 ≤ x-t-1 by linarith) (show 0 ≤ x by linarith)]
    have hi := setIntegral_mono_on (integrableOn_const (C := (4*x)⁻¹) hm.ne)
      (Complex.continuous_re.comp hcont).continuousOn.integrableOn_Icc hs low
    have hki : IntegrableOn (k x) s volume := hcont.continuousOn.integrableOn_Icc (a := (0 : ℝ)) (b := 1)
    have he : ∫ t in s, (k x t).re = (raw x).re := integral_re hki
    simp only [Function.comp_apply] at hi
    rw [he] at hi
    simp [s, Real.volume_real_Icc_of_le] at hi
    have hn := Complex.re_le_norm (raw x)
    norm_num at hi
    linarith
  apply (not_integrableOn_Ioi_inv (a := (2 : ℝ)))
  apply (hr.norm.const_mul (4 : ℝ)).integrableOn.mono' (by fun_prop)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (by linarith [show 2 < x from hx]))]
  exact point x hx
