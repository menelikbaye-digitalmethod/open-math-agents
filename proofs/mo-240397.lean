import OMAStatements.S_mo_240397

open MeasureTheory ProbabilityTheory Set OMA.S_mo_240397
open scoped ENNReal NNReal

private theorem clip_lip : LipschitzWith 1 clip := by
  unfold clip
  simpa using (LipschitzWith.const (1 : ℝ)).min ((LipschitzWith.const (-1)).max LipschitzWith.id)

private theorem clip_bound (x : ℝ) : |clip x| ≤ 1 := by
  apply abs_le.mpr
  exact ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

private theorem clip_odd (x : ℝ) : clip (-x) = -clip x := by
  by_cases h₁ : x ≤ -1
  · have h₂ : 1 ≤ -x := by linarith
    rw [clip, max_eq_right (by linarith), min_eq_left h₂, clip, max_eq_left h₁,
      min_eq_right (by norm_num)]
    norm_num
  by_cases h₂ : 1 ≤ x
  · have h₃ : -x ≤ -1 := by linarith
    rw [clip, max_eq_left h₃, min_eq_right (by norm_num), clip,
      max_eq_right (by linarith), min_eq_left h₂]
  · have h₃ : -1 ≤ x := le_of_lt (lt_of_not_ge h₁)
    have h₄ : x ≤ 1 := le_of_lt (lt_of_not_ge h₂)
    rw [clip, max_eq_right (by linarith), min_eq_right (by linarith),
      clip, max_eq_right h₃, min_eq_right h₄]

private theorem clip_mean : (∫ x, clip x ∂standard) = 0 := by
  have hneg : Measurable (fun x : ℝ => -x) := by fun_prop
  have h := integral_map (μ := standard) (f := clip)
    hneg.aemeasurable clip_lip.continuous.stronglyMeasurable.aestronglyMeasurable
  change (∫ x, clip x ∂(gaussianReal 0 1).map (fun x => -x)) =
    ∫ x, clip (-x) ∂standard at h
  rw [gaussianReal_map_neg, neg_zero] at h
  simp only [clip_odd, integral_neg] at h
  linarith

private theorem clip_event (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1) :
    {a | oneSampleDeviation clip a 1 ≤ δ} = Icc (-δ) δ := by
  ext x
  simp only [oneSampleDeviation, mul_one, clip_mean, sub_zero, mem_ofPred_eq, abs_le, mem_Icc]
  constructor
  · intro hx
    by_cases h₁ : x ≤ -1
    · have hclip : clip x = -1 := by rw [clip, max_eq_left h₁, min_eq_right (by norm_num)]
      rw [hclip] at hx
      linarith [hx.1]
    by_cases h₂ : 1 ≤ x
    · have hclip : clip x = 1 := by rw [clip, max_eq_right (by linarith), min_eq_left h₂]
      rw [hclip] at hx
      linarith [hx.2]
    · rw [clip, max_eq_right (le_of_lt (lt_of_not_ge h₁)),
        min_eq_right (le_of_lt (lt_of_not_ge h₂))] at hx
      exact hx
  · intro hx
    rw [clip, max_eq_right (by linarith [hx.1]), min_eq_right (by linarith [hx.2])]
    exact hx

private theorem unit_pdf_le_one (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
  rw [gaussianPDFReal]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  have hroot : 1 ≤ Real.sqrt (2 * Real.pi) := by
    have hpi := Real.pi_gt_three
    simpa only [Real.sqrt_one] using (Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ 2 * Real.pi))
  calc
    _ ≤ 1 * Real.exp (-(x ^ 2) / 2) := mul_le_mul_of_nonneg_right
      (by simpa [one_div] using (one_div_le_one_div_of_le zero_lt_one hroot))
      (Real.exp_pos _).le
    _ ≤ 1 := by
      rw [one_mul]
      exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by norm_num))

private theorem clip_chance (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1) :
    standard.real {a | oneSampleDeviation clip a 1 ≤ δ} ≤ 2 * δ := by
  rw [clip_event δ hδ hδ', Measure.real, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  calc
    _ ≤ ∫ _ in Icc (-δ) δ, (1 : ℝ) :=
      integral_mono (integrable_gaussianPDFReal _ _).restrict
        (integrable_const _) unit_pdf_le_one
    _ = _ := by
      rw [integral_const, smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ,
        Real.volume_Icc, ENNReal.toReal_ofReal (by linarith : 0 ≤ δ - -δ)]
      ring

private theorem singleton_width : width {1} = 0 := by
  unfold width
  simpa only [image_singleton, mul_one, csSup_singleton] using
    (integral_id_gaussianReal (μ := 0) (v := 1))

private theorem rational_measurable : Measurable rationalIndicator :=
  measurable_const.indicator (Set.countable_range _).measurableSet

private theorem rational_bound (x : ℝ) : 0 ≤ rationalIndicator x ∧ rationalIndicator x ≤ 1 := by
  by_cases hx : x ∈ Set.range ((↑) : ℚ → ℝ) <;> simp [rationalIndicator, hx]

private theorem rational_zero_mean (y : ℝ) (hy : y ≠ 0) :
    (∫ g, rationalIndicator (g * y) ∂standard) = 0 := by
  let _ : NullSingletonClass standard := nullSingletonClass_gaussianReal one_ne_zero
  have h : standard (Set.range (fun q : ℚ => (q : ℝ) / y)) = 0 :=
    (Set.countable_range _).measure_zero _
  have hn : ∀ᵐ g ∂standard, g ∉ Set.range (fun q : ℚ => (q : ℝ) / y) := by
    apply ae_iff.mpr
    simp only [not_not, ofPred_mem_eq]
    exact h
  calc
    _ = ∫ _ : ℝ, (0 : ℝ) ∂standard := by
      apply integral_congr_ae
      filter_upwards [hn] with g hg
      apply indicator_of_notMem
      rintro ⟨q, hq⟩
      exact hg ⟨q, (div_eq_iff hy).2 hq⟩
    _ = _ := integral_zero _ _

private theorem rational_sample (a r : ℝ) (hr : 0 < r) :
    ∃ y ∈ Icc (-r) r, y ≠ 0 ∧ rationalIndicator (a * y) = 1 := by
  by_cases ha : a = 0
  · refine ⟨r, ⟨by linarith, le_rfl⟩, hr.ne', ?_⟩
    simp [ha, rationalIndicator, show 0 ∈ Set.range ((↑) : ℚ → ℝ) from ⟨0, by simp⟩]
  have habs : 0 < |a| := abs_pos.mpr ha
  obtain ⟨q, hq₀, hq₁⟩ := exists_rat_btwn (mul_pos hr habs)
  let y : ℝ := (q : ℝ) / a
  have hy : y ≠ 0 := div_ne_zero (ne_of_gt hq₀) ha
  have hyb : |y| < r := by
    change |(q : ℝ) / a| < r
    rw [abs_div, abs_of_pos hq₀, div_lt_iff₀ habs]
    exact hq₁
  refine ⟨y, abs_le.mp hyb.le, hy, ?_⟩
  apply indicator_of_mem
  refine ⟨q, ?_⟩
  change (q : ℝ) = a * ((q : ℝ) / a)
  field_simp [ha]

private theorem rational_error_le_one (a y : ℝ) : oneSampleDeviation rationalIndicator a y ≤ 1 := by
  by_cases hy : y = 0
  · simp [oneSampleDeviation, hy, integral_const, Measure.real]
  · rw [oneSampleDeviation, rational_zero_mean y hy, sub_zero,
      abs_of_nonneg (rational_bound _).1]
    exact (rational_bound _).2

private theorem rational_worst (a r : ℝ) (hr : 0 < r) :
    IsGreatest ((fun y => oneSampleDeviation rationalIndicator a y) '' Icc (-r) r) 1 := by
  obtain ⟨y, hy, hy₀, hy₁⟩ := rational_sample a r hr
  refine ⟨⟨y, hy, ?_⟩, ?_⟩
  · simp [oneSampleDeviation, hy₁, rational_zero_mean y hy₀]
  · rintro _ ⟨z, _, rfl⟩
    exact rational_error_le_one a z

private theorem interval_widths (r : ℝ) (hr : 0 < r) :
    width (Icc (-r) r) = absoluteWidth (Icc (-r) r) ∧
      absoluteWidth (Icc (-r) r) = r * (∫ g, |g| ∂standard) := by
  have h1 (g : ℝ) : sSup ((fun y : ℝ => |g * y|) '' Icc (-r) r) = r * |g| := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨r, ⟨by linarith, le_rfl⟩, ?_⟩, ?_⟩
    · change |g * r| = r * |g|
      rw [abs_mul, abs_of_pos hr, mul_comm]
    · rintro _ ⟨y, hy, rfl⟩
      change |g * y| ≤ r * |g|
      rw [abs_mul, mul_comm r]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr hy) (abs_nonneg g)
  have h2 (g : ℝ) : sSup ((fun y : ℝ => g * y) '' Icc (-r) r) = r * |g| := by
    apply IsGreatest.csSup_eq
    refine ⟨?_, ?_⟩
    · by_cases hg : 0 ≤ g
      · exact ⟨r, ⟨by linarith, le_rfl⟩, by rw [abs_of_nonneg hg, mul_comm]⟩
      · exact ⟨-r, ⟨le_rfl, by linarith⟩, by rw [abs_of_neg (lt_of_not_ge hg)]; ring⟩
    · rintro _ ⟨y, hy, rfl⟩
      calc
        _ ≤ |g * y| := le_abs_self _
        _ ≤ _ := by
          rw [abs_mul, mul_comm r]
          exact mul_le_mul_of_nonneg_left (abs_le.mpr hy) (abs_nonneg g)
  simp only [width, absoluteWidth, h1, h2, integral_const_mul, true_and]

theorem OMA.solution : type_of% @OMA.S_mo_240397.main := by
  refine ⟨⟨clip_lip, clip_bound, singleton_width, clip_chance⟩,
    ⟨rational_measurable, rational_bound, ?_⟩⟩
  intro r hr _
  exact ⟨(interval_widths r hr).1, (interval_widths r hr).2, fun a => rational_worst a r hr⟩
