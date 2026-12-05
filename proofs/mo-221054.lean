import OMAStatements.S_mo_221054

namespace OMA.P_mo_221054

open Filter Topology OMA.S_mo_221054

/-- The integrand of an arc integral around the center `c`, as a function of the angle. -/
noncomputable def G (a ε : ℝ) (c : ℂ) (φ : ℝ) : ℂ :=
  integrand a (c + ε * Complex.exp (φ * Complex.I)) * (ε * Complex.exp (φ * Complex.I) * Complex.I)

lemma integrand_neg (a : ℝ) (z : ℂ) : integrand a (-z) = integrand a z := by
  unfold integrand
  rw [mul_neg, Complex.tanh_neg, neg_sq]
  ring

lemma exp_add_pi (φ : ℝ) :
    Complex.exp (((φ + Real.pi : ℝ) : ℂ) * Complex.I) = -Complex.exp (φ * Complex.I) := by
  have h : (((φ + Real.pi : ℝ) : ℂ) * Complex.I) = φ * Complex.I + Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

lemma exp_add_two_pi (φ : ℝ) :
    Complex.exp (((φ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) = Complex.exp (φ * Complex.I) := by
  have h : (((φ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      φ * Complex.I + 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I]
  ring

lemma G_neg (a ε : ℝ) (c : ℂ) (φ : ℝ) : G a ε (-c) φ = -G a ε c (φ + Real.pi) := by
  unfold G
  rw [exp_add_pi]
  have h2 : -c + (ε : ℂ) * Complex.exp (φ * Complex.I) =
      -(c + (ε : ℂ) * (-Complex.exp (φ * Complex.I))) := by ring
  rw [h2, integrand_neg]
  ring

lemma G_periodic (a ε : ℝ) (c : ℂ) : Function.Periodic (G a ε c) (2 * Real.pi) := by
  intro φ
  unfold G
  rw [exp_add_two_pi]

lemma arc_neg (a ε φ₀ φ₁ : ℝ) (c : ℂ) :
    arcIntegral (integrand a) (-c) ε φ₀ φ₁ =
      -∫ φ in (φ₀ + Real.pi)..(φ₁ + Real.pi), G a ε c φ := by
  have h : arcIntegral (integrand a) (-c) ε φ₀ φ₁ = ∫ φ in φ₀..φ₁, G a ε (-c) φ := rfl
  rw [h]
  simp_rw [G_neg]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_add_right (G a ε c) Real.pi]

lemma sum_zero (a ε : ℝ) (c : ℂ)
    (hint : ∀ x y : ℝ, IntervalIntegrable (G a ε c) MeasureTheory.volume x y) :
    (arcIntegral (integrand a) c ε (Real.pi / 2) (-Real.pi)
        + arcIntegral (integrand a) c ε Real.pi (Real.pi / 2))
      + (arcIntegral (integrand a) (-c) ε Real.pi (-(Real.pi / 2))
        + arcIntegral (integrand a) (-c) ε (-(Real.pi / 2)) (-Real.pi)) = 0 := by
  have eC : arcIntegral (integrand a) (-c) ε Real.pi (-(Real.pi / 2)) =
      -∫ φ in (2 * Real.pi)..(Real.pi / 2), G a ε c φ := by
    rw [arc_neg]
    have h1 : Real.pi + Real.pi = 2 * Real.pi := by ring
    have h2 : -(Real.pi / 2) + Real.pi = Real.pi / 2 := by ring
    rw [h1, h2]
  have eD : arcIntegral (integrand a) (-c) ε (-(Real.pi / 2)) (-Real.pi) =
      -∫ φ in (Real.pi / 2)..0, G a ε c φ := by
    rw [arc_neg]
    have h2 : -(Real.pi / 2) + Real.pi = Real.pi / 2 := by ring
    have h3 : -Real.pi + Real.pi = 0 := by ring
    rw [h2, h3]
  have eA : arcIntegral (integrand a) c ε (Real.pi / 2) (-Real.pi) =
      ∫ φ in (Real.pi / 2)..(-Real.pi), G a ε c φ := rfl
  have eB : arcIntegral (integrand a) c ε Real.pi (Real.pi / 2) =
      ∫ φ in Real.pi..(Real.pi / 2), G a ε c φ := rfl
  rw [eA, eB, eC, eD]
  have h1 : (∫ φ in Real.pi..(Real.pi / 2), G a ε c φ)
      + ∫ φ in (Real.pi / 2)..(-Real.pi), G a ε c φ
      = ∫ φ in Real.pi..(-Real.pi), G a ε c φ :=
    intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)
  have h2 : (∫ φ in (2 * Real.pi)..(Real.pi / 2), G a ε c φ)
      + ∫ φ in (Real.pi / 2)..0, G a ε c φ
      = ∫ φ in (2 * Real.pi)..0, G a ε c φ :=
    intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)
  have s1 : (∫ φ in Real.pi..(-Real.pi), G a ε c φ)
      = -∫ φ in (-Real.pi)..Real.pi, G a ε c φ :=
    intervalIntegral.integral_symm _ _
  have s2 : (∫ φ in (2 * Real.pi)..0, G a ε c φ)
      = -∫ φ in (0 : ℝ)..(2 * Real.pi), G a ε c φ :=
    intervalIntegral.integral_symm _ _
  have hp := (G_periodic a ε c).intervalIntegral_add_eq (-Real.pi) 0
  have e4 : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have e5 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
  rw [e4, e5] at hp
  linear_combination h1 - h2 + s1 - s2 - hp

lemma exists_delta (b : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → ∀ k : ℤ, ε ≠ |b + k| := by
  have hf0 : 0 ≤ Int.fract b := Int.fract_nonneg b
  have hf1 : Int.fract b < 1 := Int.fract_lt_one b
  have hb : Int.fract b + (⌊b⌋ : ℝ) = b := Int.fract_add_floor b
  by_cases hu : Int.fract b = 0
  · refine ⟨1, one_pos, fun ε hε hε1 k hk => ?_⟩
    have key : b + k = ((⌊b⌋ + k : ℤ) : ℝ) := by push_cast; linarith
    rw [key] at hk
    by_cases hm : ⌊b⌋ + k = 0
    · rw [hm] at hk
      simp at hk
      linarith
    · have h1 : (1 : ℝ) ≤ |((⌊b⌋ + k : ℤ) : ℝ)| := by
        have := Int.one_le_abs hm
        exact_mod_cast this
      linarith
  · have hu' : 0 < Int.fract b := lt_of_le_of_ne hf0 (Ne.symm hu)
    refine ⟨min (Int.fract b) (1 - Int.fract b), lt_min hu' (by linarith), fun ε hε hεδ k hk => ?_⟩
    have key : b + k = Int.fract b + ((⌊b⌋ + k : ℤ) : ℝ) := by push_cast; linarith
    rw [key] at hk
    have h1 := min_le_left (Int.fract b) (1 - Int.fract b)
    have h2 := min_le_right (Int.fract b) (1 - Int.fract b)
    rcases le_or_gt 0 (⌊b⌋ + k) with hm | hm
    · have hm' : (0 : ℝ) ≤ ((⌊b⌋ + k : ℤ) : ℝ) := by exact_mod_cast hm
      rw [abs_of_nonneg (by linarith)] at hk
      linarith
    · have hm' : ((⌊b⌋ + k : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : ⌊b⌋ + k ≤ -1)
      rw [abs_of_neg (by linarith)] at hk
      linarith

lemma eventually_good (a : ℝ) (ha : 0 < a) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < a ∧ ∀ k : ℤ, ε ≠ |a + 1 / 2 + k| := by
  obtain ⟨δ, hδ, hδ'⟩ := exists_delta (a + 1 / 2)
  have hmem : Set.Ioo (0 : ℝ) (min δ a) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (lt_min hδ ha)
  filter_upwards [hmem] with ε hε
  exact ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_right _ _),
    hδ' ε hε.1 (lt_of_lt_of_le hε.2 (min_le_left _ _))⟩

lemma norm_log_le (w : ℂ) : ‖Complex.log w‖ ≤ |Real.log ‖w‖| + Real.pi := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.log_re, Complex.log_im]
  exact add_le_add le_rfl (Complex.abs_arg_le_pi w)

lemma norm_integrand_le (a : ℝ) (z : ℂ) (C₁ C₂ : ℝ)
    (h1 : ‖z * Complex.tanh (Real.pi * z)‖ ≤ C₁)
    (h2 : |Real.log ‖z ^ 2 + (a : ℂ) ^ 2‖| ≤ C₂) :
    ‖integrand a z‖ ≤ C₁ * (C₂ + Real.pi) := by
  have h3 : ‖Complex.log (z ^ 2 + (a : ℂ) ^ 2)‖ ≤ C₂ + Real.pi :=
    (norm_log_le _).trans (by linarith)
  unfold integrand
  rw [norm_mul]
  exact mul_le_mul h1 h3 (norm_nonneg _) ((norm_nonneg _).trans h1)

lemma measurable_integrand (a : ℝ) : Measurable (integrand a) := by
  have htanh : Measurable (fun z : ℂ => Complex.tanh (Real.pi * z)) := by
    have : (fun z : ℂ => Complex.tanh (Real.pi * z)) =
        fun z => Complex.sinh (Real.pi * z) / Complex.cosh (Real.pi * z) := by
      funext z; rfl
    rw [this]
    exact (Complex.continuous_sinh.comp (continuous_const.mul continuous_id)).measurable.div
      (Complex.continuous_cosh.comp (continuous_const.mul continuous_id)).measurable
  have hlog : Measurable (fun z : ℂ => Complex.log (z ^ 2 + (a : ℂ) ^ 2)) :=
    Complex.measurable_log.comp (by fun_prop)
  exact (measurable_id.mul htanh).mul hlog

lemma cosh_ne_zero_of_mem_sphere (a ε : ℝ) (hpole : ∀ k : ℤ, ε ≠ |a + 1 / 2 + k|) (z : ℂ)
    (hz : z ∈ Metric.sphere ((a : ℂ) * Complex.I) ε) : Complex.cosh (Real.pi * z) ≠ 0 := by
  intro h
  have h' : Complex.cos (Real.pi * z * Complex.I) = 0 := by
    rw [Complex.cos_mul_I]; exact h
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.1 h'
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hzk : z = -((2 * k + 1) / 2 : ℂ) * Complex.I := by
    apply mul_left_cancel₀ hπ
    linear_combination (-Complex.I) * hk + (Real.pi * z) * Complex.I_sq
  have hnorm : ‖z - (a : ℂ) * Complex.I‖ = |a + 1 / 2 + k| := by
    have : z - (a : ℂ) * Complex.I = (((-(a + 1 / 2 + k) : ℝ)) : ℂ) * Complex.I := by
      rw [hzk]; push_cast; ring
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg]
  rw [mem_sphere_iff_norm] at hz
  exact hpole k (hz.symm.trans hnorm)

lemma w_ne_zero (a ε : ℝ) (hε : 0 < ε) (hεa : ε < a) (z : ℂ)
    (hz : z ∈ Metric.sphere ((a : ℂ) * Complex.I) ε) : z ^ 2 + (a : ℂ) ^ 2 ≠ 0 := by
  intro h
  have hfac : (z - a * Complex.I) * (z + a * Complex.I) = 0 := by
    linear_combination h - (a : ℂ) ^ 2 * Complex.I_sq
  rw [mem_sphere_iff_norm] at hz
  rcases mul_eq_zero.1 hfac with h1 | h1
  · rw [h1, norm_zero] at hz
    linarith
  · have hz2 : z - (a : ℂ) * Complex.I = (((-(2 * a) : ℝ)) : ℂ) * Complex.I := by
      have : z = -((a : ℂ) * Complex.I) := by linear_combination h1
      rw [this]; push_cast; ring
    rw [hz2, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by linarith)] at hz
    linarith

lemma integrable_G (a ε : ℝ) (hε : 0 < ε) (hεa : ε < a)
    (hpole : ∀ k : ℤ, ε ≠ |a + 1 / 2 + k|) (x y : ℝ) :
    IntervalIntegrable (G a ε ((a : ℂ) * Complex.I)) MeasureTheory.volume x y := by
  have hS : IsCompact (Metric.sphere ((a : ℂ) * Complex.I) ε) := isCompact_sphere _ _
  have hP : ContinuousOn (fun z : ℂ => z * Complex.tanh (Real.pi * z))
      (Metric.sphere ((a : ℂ) * Complex.I) ε) := by
    intro z hz
    refine ContinuousAt.continuousWithinAt ?_
    have hcz := cosh_ne_zero_of_mem_sphere a ε hpole z hz
    have h1 : ContinuousAt
        (fun z : ℂ => Complex.sinh (Real.pi * z) / Complex.cosh (Real.pi * z)) z :=
      ContinuousAt.div
        (Complex.continuous_sinh.comp (continuous_const.mul continuous_id)).continuousAt
        (Complex.continuous_cosh.comp (continuous_const.mul continuous_id)).continuousAt hcz
    exact continuousAt_id.mul h1
  have hQ : ContinuousOn (fun z : ℂ => Real.log ‖z ^ 2 + (a : ℂ) ^ 2‖)
      (Metric.sphere ((a : ℂ) * Complex.I) ε) := by
    refine ContinuousOn.log ?_ ?_
    · exact (by fun_prop : Continuous fun z : ℂ => ‖z ^ 2 + (a : ℂ) ^ 2‖).continuousOn
    · intro z hz
      exact norm_ne_zero_iff.2 (w_ne_zero a ε hε hεa z hz)
  obtain ⟨C₁, hC₁⟩ := hS.exists_bound_of_continuousOn hP
  obtain ⟨C₂, hC₂⟩ := hS.exists_bound_of_continuousOn hQ
  have hmem : ∀ φ : ℝ, (a : ℂ) * Complex.I + ε * Complex.exp (φ * Complex.I) ∈
      Metric.sphere ((a : ℂ) * Complex.I) ε := by
    intro φ
    rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
  have hbound : ∀ φ : ℝ, ‖G a ε ((a : ℂ) * Complex.I) φ‖ ≤ C₁ * (C₂ + Real.pi) * ε := by
    intro φ
    have hz := hmem φ
    have h4 := norm_integrand_le a _ C₁ C₂ (hC₁ _ hz)
      (by rw [← Real.norm_eq_abs]; exact hC₂ _ hz)
    unfold G
    rw [norm_mul]
    have h5 : ‖(ε : ℂ) * Complex.exp (φ * Complex.I) * Complex.I‖ = ε := by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
    rw [h5]
    exact mul_le_mul_of_nonneg_right h4 hε.le
  have hmeas : Measurable (G a ε ((a : ℂ) * Complex.I)) := by
    unfold G
    exact ((measurable_integrand a).comp (by fun_prop)).mul (by fun_prop)
  exact intervalIntegrable_iff.2 (MeasureTheory.Measure.integrableOn_of_bounded
    (M := C₁ * (C₂ + Real.pi) * ε) measure_Ioc_lt_top.ne hmeas.aestronglyMeasurable
    (MeasureTheory.ae_of_all _ hbound))

lemma main_aux : ∀ a : ℝ, 0 < a →
    Tendsto
      (fun ε : ℝ =>
        (arcIntegral (integrand a) (a * Complex.I) ε (Real.pi / 2) (-Real.pi)
          + arcIntegral (integrand a) (a * Complex.I) ε Real.pi (Real.pi / 2))
        + (arcIntegral (integrand a) (-(a * Complex.I)) ε Real.pi (-(Real.pi / 2))
          + arcIntegral (integrand a) (-(a * Complex.I)) ε (-(Real.pi / 2)) (-Real.pi)))
      (𝓝[>] 0) (𝓝 0) := by
  intro a ha
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (arcIntegral (integrand a) (a * Complex.I) ε (Real.pi / 2) (-Real.pi)
          + arcIntegral (integrand a) (a * Complex.I) ε Real.pi (Real.pi / 2))
        + (arcIntegral (integrand a) (-(a * Complex.I)) ε Real.pi (-(Real.pi / 2))
          + arcIntegral (integrand a) (-(a * Complex.I)) ε (-(Real.pi / 2)) (-Real.pi)) = 0 := by
    filter_upwards [eventually_good a ha] with ε hε
    exact sum_zero a ε _ (integrable_G a ε hε.1 hε.2.1 hε.2.2)
  exact Tendsto.congr' (hev.mono fun ε h => h.symm) tendsto_const_nhds

end OMA.P_mo_221054

theorem OMA.solution : type_of% @OMA.S_mo_221054.main := by
  exact OMA.P_mo_221054.main_aux
