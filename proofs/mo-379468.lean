import OMAStatements.S_mo_379468

/- Crux (parabolic averaging). For every natural number d, there exist
K > 0 and L > 0 such that for every smooth u : ℝ × Space d → ℝ
with compact topological support contained in cylinder d, for every t ∈ (0,1)
and every x : Space d,
  ‖gradient (fun y => u (t, y)) x‖ ≤
    ∫ a in (0,1), ∫ y in closedBall 0 1,
      K * |deriv (fun τ => u (τ, x + a • y)) (t + a²)| +
      L * ‖spatialHessian u (t + a²) (x + a • y)‖.
The integrals are Lebesgue integrals. Differentiate the unit-mass spatial
mollification of the gradient along (t + a², x + a • y), and transfer the
time-gradient term to the mollifier by integration by parts in y.
The factor 2a cancels the spatial scaling in that integration by parts.
Numerical check: midpoint integration of the resulting signed formula on
sixteen slices of a compactly supported one-dimensional product bump. -/

namespace OMA.S_mo_379468

open MeasureTheory Set Filter
open scoped ENNReal NNReal

private abbrev ratBall (i : ℚ × ℚ) : Set ℝ :=
  Metric.ball (i.1 : ℝ) (i.2 : ℝ)

private noncomputable def timeMax (f : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ⨆ i : ℚ × ℚ, (ratBall i).indicator
    (fun _ => (∫⁻ x in ratBall i, f x) / volume (ratBall i)) t

private theorem measurable_timeMax (f : ℝ → ℝ≥0∞) : Measurable (timeMax f) := by
  exact Measurable.iSup fun _ => measurable_const.indicator Metric.isOpen_ball.measurableSet

private theorem timeMax_le_const {f : ℝ → ℝ≥0∞} {K : ℝ≥0∞}
    (hf : ∀ x, f x ≤ K) (x : ℝ) : timeMax f x ≤ K := by
  apply iSup_le
  intro i
  by_cases h : x ∈ ratBall i
  · rw [indicator_of_mem h]
    calc
      (∫⁻ y in ratBall i, f y) / volume (ratBall i)
          ≤ (∫⁻ _ in ratBall i, K) / volume (ratBall i) := by
            gcongr
            exact hf _
      _ ≤ K := by
        rw [setLIntegral_const]
        by_cases hv : volume (ratBall i) = 0
        · simp [hv]
        · rw [ENNReal.mul_div_cancel_right hv (by rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top)]
  · simp [indicator_of_notMem h]

/-- The weak bound with the part of f below half the level removed. -/
private theorem timeMax_level {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    {a : ℝ≥0∞} (ha : a ≠ 0) (ha' : a ≠ ∞) :
    a * volume {x | a < timeMax f x} ≤
      8 * ∫⁻ x in {x | a / 2 < f x}, f x := by
  let g := {x | a / 2 < f x}.indicator f
  have hgint : (∫⁻ x, g x) = ∫⁻ x in {x | a / 2 < f x}, f x :=
    lintegral_indicator (measurableSet_lt measurable_const hf) f
  rw [← hgint]
  by_cases hG : (∫⁻ x, g x) = ∞
  · simp [hG]
  let good : Set (ℚ × ℚ) :=
    {i | 0 < (i.2 : ℝ) ∧ a * volume (ratBall i) < ∫⁻ x in ratBall i, f x}
  have hhalf : a / 2 ≠ 0 := ENNReal.div_ne_zero.mpr ⟨ha, by norm_num⟩
  have hhalf' : a / 2 ≠ ∞ := ENNReal.div_ne_top ha' (by norm_num)
  have h2 : a / 2 + a / 2 = a := by
    rw [← two_mul, mul_comm, ENNReal.div_mul_cancel] <;> norm_num
  have hgood (i : ℚ × ℚ) (hi : i ∈ good) :
      (a / 2) * volume (ratBall i) ≤ ∫⁻ x in ratBall i, g x := by
    have hsplit : (∫⁻ x in ratBall i, f x) ≤
        (a / 2) * volume (ratBall i) + ∫⁻ x in ratBall i, g x := by
      rw [← setLIntegral_const, ← lintegral_add_left measurable_const]
      apply lintegral_mono
      intro x
      by_cases hx : a / 2 < f x
      · simp [g, hx]
      · simpa [g, hx] using le_of_not_gt hx
    by_contra! h
    apply (not_le_of_gt hi.2)
    calc
      (∫⁻ x in ratBall i, f x)
        ≤ (a / 2) * volume (ratBall i) + ∫⁻ x in ratBall i, g x := hsplit
      _ ≤ (a / 2) * volume (ratBall i) + (a / 2) * volume (ratBall i) := by gcongr
      _ = a * volume (ratBall i) := by rw [← add_mul, h2]
  have hR (i : ℚ × ℚ) (hi : i ∈ good) :
      (i.2 : ℝ) ≤ ((∫⁻ x, g x) / (a / 2)).toReal := by
    have h := (hgood i hi).trans (setLIntegral_le_lintegral _ _)
    rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hhalf) (Or.inl hhalf')] at h
    have h' := ENNReal.toReal_mono (ENNReal.div_ne_top hG hhalf) h
    rw [Real.volume_ball, ENNReal.toReal_ofReal (by linarith [hi.1])] at h'
    linarith [hi.1]
  obtain ⟨u, hu, hdisj, hcover⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball good
      (fun i => (i.1 : ℝ)) (fun i => (i.2 : ℝ)) _ hR 4 (by norm_num)
  let big : ℚ × ℚ → Set ℝ := fun i => Metric.ball (i.1 : ℝ) (4 * (i.2 : ℝ))
  have hsub : {x | a < timeMax f x} ⊆ ⋃ i ∈ u, big i := by
    intro x hx
    change a < timeMax f x at hx
    unfold timeMax at hx
    obtain ⟨i, hi⟩ := lt_iSup_iff.mp hx
    have hxball : x ∈ ratBall i := by
      by_contra h
      simp [indicator_of_notMem h, not_lt_zero] at hi
    rw [indicator_of_mem hxball] at hi
    have hv : volume (ratBall i) ≠ 0 := by
      rw [Real.volume_ball]
      exact ENNReal.ofReal_ne_zero_iff.mpr
        (mul_pos (by norm_num) (Metric.pos_of_mem_ball hxball))
    have hi' : i ∈ good := ⟨Metric.pos_of_mem_ball hxball,
      (ENNReal.lt_div_iff_mul_lt (Or.inl hv) (Or.inl (by rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top))).mp hi⟩
    obtain ⟨j, hj, hj'⟩ := hcover i hi'
    exact mem_iUnion₂.mpr ⟨j, hj, hj' hxball⟩
  have hbig (i : u) : volume (big i) = 4 * volume (ratBall i) := by
    simp only [big, Real.volume_ball]
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  have hc : u.Countable := Set.to_countable _
  calc
    a * volume {x | a < timeMax f x} ≤ a * volume (⋃ i ∈ u, big i) := by
      gcongr
    _ ≤ a * ∑' i : u, volume (big i) := by
      gcongr
      exact measure_biUnion_le volume hc big
    _ ≤ 8 * ∑' i : u, ∫⁻ x in ratBall i, g x := by
      simp only [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun i => ?_
      rw [hbig]
      have heq : a * (4 * volume (ratBall i)) =
          8 * ((a / 2) * volume (ratBall i)) := by
        have h2a : 2 * (a / 2) = a := by rwa [two_mul]
        calc
          a * (4 * volume (ratBall i)) = 4 * (a * volume (ratBall i)) := by ac_rfl
          _ = 4 * (2 * (a / 2) * volume (ratBall i)) := by rw [h2a]
          _ = 8 * ((a / 2) * volume (ratBall i)) := by ring
      rw [heq]
      gcongr
      exact hgood i (hu i.property)
    _ = 8 * ∫⁻ x in ⋃ i ∈ u, ratBall i, g x := by
      rw [lintegral_biUnion hc (fun _ _ => Metric.isOpen_ball.measurableSet) hdisj]
    _ ≤ 8 * ∫⁻ x, g x := by
      gcongr
      exact Measure.restrict_le_self

private theorem timeMax_lintegral_rpow (q : ℝ) (hq : 1 < q) :
    ∃ K : ℝ≥0∞, 0 < K ∧ K < ∞ ∧
      ∀ f : ℝ → ℝ≥0∞, Measurable f → (∃ B < ∞, ∀ x, f x ≤ B) →
        (∫⁻ x, timeMax f x ^ q) ≤ K * ∫⁻ x, f x ^ q := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  let k := ENNReal.ofReal q * 8 / ENNReal.ofReal (q - 1)
  have hk₀ : k ≠ 0 := by
    unfold k
    apply ENNReal.div_ne_zero.mpr
    constructor
    · exact mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr hq0) (by norm_num)
    · exact ENNReal.ofReal_ne_top
  have hk₁ : k ≠ ∞ := by
    exact ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num))
      (ENNReal.ofReal_ne_zero_iff.mpr hq1)
  let w : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (q - 1)
  have hw₀ : w ≠ 0 := by
    exact (ENNReal.rpow_eq_zero_iff_of_pos hq1).not.mpr (by norm_num)
  have hw₁ : w ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hq1.le (by norm_num)
  refine ⟨k * w, pos_iff_ne_zero.mpr (mul_ne_zero hk₀ hw₀),
    lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hk₁ hw₁), ?_⟩
  intro f hf
  rintro ⟨B, hB, hfB⟩
  have hft (x : ℝ) : f x ≠ ∞ := ne_top_of_le_ne_top hB.ne (hfB x)
  have hMt (x : ℝ) : timeMax f x ≠ ∞ :=
    ne_top_of_le_ne_top hB.ne (timeMax_le_const hfB x)
  let μ : Measure ℝ := volume.withDensity f
  let F : ℝ → ℝ := fun x => 2 * (f x).toReal
  have hF : Measurable F := hf.ennreal_toReal.const_mul 2
  have hM := (measurable_timeMax f).ennreal_toReal
  have htail (a : ℝ) (ha : 0 < a) :
      ENNReal.ofReal a * volume {x | a < (timeMax f x).toReal} ≤
        8 * μ {x | a < F x} := by
    have e₁ : {x | a < (timeMax f x).toReal} = {x | ENNReal.ofReal a < timeMax f x} := by
      ext x
      exact (ENNReal.ofReal_lt_iff_lt_toReal ha.le (hMt x)).symm
    have e₂ : {x | a < F x} = {x | ENNReal.ofReal a / 2 < f x} := by
      ext x
      change a < 2 * (f x).toReal ↔ ENNReal.ofReal a / 2 < f x
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_div_of_pos (by norm_num)]
      rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (hft x)]
      constructor <;> intro h <;> linarith only [h]
    rw [e₁, withDensity_apply f (measurableSet_lt measurable_const hF), e₂]
    exact timeMax_level hf (ENNReal.ofReal_ne_zero_iff.mpr ha) ENNReal.ofReal_ne_top
  have hweight :
      (∫⁻ a in Ioi (0 : ℝ), volume {x | a < (timeMax f x).toReal} *
          ENNReal.ofReal (a ^ (q - 1))) ≤
        8 * ∫⁻ a in Ioi (0 : ℝ), μ {x | a < F x} * ENNReal.ofReal (a ^ (q - 2)) := by
    rw [← lintegral_const_mul' _ _ (by norm_num)]
    apply lintegral_mono_ae
    filter_upwards [self_mem_ae_restrict (μ := volume) measurableSet_Ioi] with a ha
    have ha' : 0 < a := ha
    have e : ENNReal.ofReal (a ^ (q - 1)) =
        ENNReal.ofReal a * ENNReal.ofReal (a ^ (q - 2)) := by
      rw [← ENNReal.ofReal_mul ha'.le]
      have h := Real.rpow_add ha' (1 : ℝ) (q - 2)
      rw [Real.rpow_one, show 1 + (q - 2) = q - 1 by ring] at h
      rw [h]
    rw [e]
    calc
      volume {x | a < (timeMax f x).toReal} *
          (ENNReal.ofReal a * ENNReal.ofReal (a ^ (q - 2))) =
        (ENNReal.ofReal a * volume {x | a < (timeMax f x).toReal}) *
          ENNReal.ofReal (a ^ (q - 2)) := by ac_rfl
      _ ≤ (8 * μ {x | a < F x}) * ENNReal.ofReal (a ^ (q - 2)) :=
        mul_le_mul_of_nonneg_right (htail a ha') bot_le
      _ = _ := by rw [mul_assoc]
  have hL := lintegral_rpow_eq_lintegral_meas_lt_mul (volume : Measure ℝ)
    (Eventually.of_forall fun x => ENNReal.toReal_nonneg (a := timeMax f x))
    hM.aemeasurable hq0
  have hR := lintegral_rpow_eq_lintegral_meas_lt_mul μ
    (Eventually.of_forall fun x => show 0 ≤ F x by unfold F; positivity)
    hF.aemeasurable hq1
  have hRe : q - 1 - 1 = q - 2 := by ring
  rw [hRe] at hR
  have hpow (x : ℝ) : ENNReal.ofReal (F x ^ (q - 1)) = w * f x ^ (q - 1) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (by unfold F; positivity) hq1.le]
    simp only [F, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_toReal (hft x), ENNReal.mul_rpow_of_nonneg _ _ hq1.le]
    norm_num [w]
  have hFm : Measurable (fun x => ENNReal.ofReal (F x ^ (q - 1))) :=
    (hF.pow_const _).ennreal_ofReal
  dsimp only [μ] at hR
  rw [lintegral_withDensity_eq_lintegral_mul volume hf hFm] at hR
  simp only [Pi.mul_apply] at hR
  have hprod (x : ℝ) : f x * ENNReal.ofReal (F x ^ (q - 1)) = w * f x ^ q := by
    rw [hpow, ← mul_assoc, mul_comm (f x) w, mul_assoc]
    nth_rw 1 [← ENNReal.rpow_one (f x)]
    rw [← ENNReal.rpow_add_of_nonneg _ _ zero_le_one hq1.le, show 1 + (q - 1) = q by ring]
  simp_rw [hprod, lintegral_const_mul' _ _ hw₁] at hR
  have hR' : (∫⁻ a in Ioi (0 : ℝ), μ {x | a < F x} * ENNReal.ofReal (a ^ (q - 2))) =
      (w * ∫⁻ x, f x ^ q) / ENNReal.ofReal (q - 1) := by
    dsimp only [μ]
    rw [hR, mul_comm (ENNReal.ofReal (q - 1)), ENNReal.mul_div_cancel_right
      (ENNReal.ofReal_ne_zero_iff.mpr hq1) ENNReal.ofReal_ne_top]
  calc
    (∫⁻ x, timeMax f x ^ q) =
      ∫⁻ x, ENNReal.ofReal ((timeMax f x).toReal ^ q) := by
        congr with x
        rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq0.le, ENNReal.ofReal_toReal (hMt x)]
    _ ≤ ENNReal.ofReal q * (8 * ∫⁻ a in Ioi (0 : ℝ), μ {x | a < F x} *
        ENNReal.ofReal (a ^ (q - 2))) := by
      rw [hL]
      exact mul_le_mul_of_nonneg_left hweight bot_le
    _ = k * w * ∫⁻ x, f x ^ q := by
      rw [hR']
      simp only [k, div_eq_mul_inv]
      ac_rfl

private theorem lintegral_rpow_Ioc {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫⁻ t in Ioc (0 : ℝ) a, ENNReal.ofReal t ^ (b - 1)) =
      ENNReal.ofReal a ^ b / ENNReal.ofReal b := by
  have hb' : -1 < b - 1 := by linarith
  have hint := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := a) hb'
  have hnn : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) a), 0 ≤ t ^ (b - 1) := by
    filter_upwards [self_mem_ae_restrict (μ := volume) measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg ht.1.le _
  calc
    (∫⁻ t in Ioc (0 : ℝ) a, ENNReal.ofReal t ^ (b - 1)) =
      ∫⁻ t in Ioc (0 : ℝ) a, ENNReal.ofReal (t ^ (b - 1)) := by
        apply lintegral_congr_ae
        filter_upwards [self_mem_ae_restrict (μ := volume) measurableSet_Ioc] with t ht
        exact ENNReal.ofReal_rpow_of_pos ht.1
    _ = ENNReal.ofReal (∫ t in (0 : ℝ)..a, t ^ (b - 1)) := by
      rw [intervalIntegral.integral_of_le ha.le, ofReal_integral_eq_lintegral_ofReal hint.1 hnn]
    _ = _ := by
      rw [integral_rpow (Or.inl hb'), sub_add_cancel, Real.zero_rpow hb.ne', sub_zero,
        ENNReal.ofReal_div_of_pos hb, ENNReal.ofReal_rpow_of_pos ha]

private theorem lintegral_rpow_Ioi {a b : ℝ} (ha : 0 < a) (hb : b < 0) :
    (∫⁻ t in Ioi a, ENNReal.ofReal t ^ (b - 1)) =
      ENNReal.ofReal a ^ b / ENNReal.ofReal (-b) := by
  have hb' : b - 1 < -1 := by linarith
  have hnn : ∀ᵐ t ∂volume.restrict (Ioi a), 0 ≤ t ^ (b - 1) := by
    filter_upwards [self_mem_ae_restrict (μ := volume) measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (ha.trans ht).le _
  calc
    (∫⁻ t in Ioi a, ENNReal.ofReal t ^ (b - 1)) =
      ∫⁻ t in Ioi a, ENNReal.ofReal (t ^ (b - 1)) := by
        apply lintegral_congr_ae
        filter_upwards [self_mem_ae_restrict (μ := volume) measurableSet_Ioi] with t ht
        exact ENNReal.ofReal_rpow_of_pos (ha.trans ht)
    _ = ENNReal.ofReal (∫ t in Ioi a, t ^ (b - 1)) :=
      (ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hb' ha) hnn).symm
    _ = _ := by
      rw [integral_Ioi_rpow_of_lt hb' ha, sub_add_cancel, neg_div, ← div_neg,
        ENNReal.ofReal_div_of_pos (neg_pos.mpr hb), ENNReal.ofReal_rpow_of_pos ha]

private noncomputable def timeCumulative (f : ℝ → ℝ≥0∞) (t a : ℝ) : ℝ≥0∞ :=
  ∫⁻ h in Ioo 0 a, f (t + h)

private theorem timeCumulative_le_max {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    (t : ℝ) {a : ℝ} (ha : 0 < a) :
    timeCumulative f t a ≤ ENNReal.ofReal (6 * a) * timeMax f t := by
  have hpre : (t + ·) ⁻¹' Ioo t (t + a) = Ioo 0 a := by
    rw [preimage_const_add_Ioo, sub_self, add_sub_cancel_left]
  have hmap := (measurePreserving_add_left (volume : Measure ℝ) t).setLIntegral_comp_preimage
    (s := Ioo t (t + a)) measurableSet_Ioo hf
  rw [hpre] at hmap
  obtain ⟨c, hc₁, hc₂⟩ := exists_rat_btwn (show t - a < t by linarith)
  obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn (show 2 * a < 3 * a by linarith)
  let i : ℚ × ℚ := (c, r)
  have hsub : Ioo t (t + a) ⊆ ratBall i := by
    intro y hy
    show y ∈ Metric.ball (c : ℝ) (r : ℝ)
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have ht : t ∈ ratBall i := by
    show t ∈ Metric.ball (c : ℝ) (r : ℝ)
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith, by linarith⟩
  have hvol : volume (ratBall i) ≤ ENNReal.ofReal (6 * a) := by
    rw [Real.volume_ball]
    exact ENNReal.ofReal_le_ofReal (by change 2 * (r : ℝ) ≤ 6 * a; linarith)
  have hi : (∫⁻ y in ratBall i, f y) / volume (ratBall i) ≤ timeMax f t := by
    have h := le_iSup (fun j : ℚ × ℚ => (ratBall j).indicator
        (fun _ => (∫⁻ x in ratBall j, f x) / volume (ratBall j)) t) i
    rwa [indicator_of_mem ht] at h
  have hv₀ : volume (ratBall i) ≠ 0 := by
    rw [Real.volume_ball, ENNReal.ofReal_ne_zero_iff]
    change 0 < 2 * (r : ℝ)
    linarith
  have hv₁ : volume (ratBall i) ≠ ∞ := by
    rw [Real.volume_ball]
    exact ENNReal.ofReal_ne_top
  calc
    timeCumulative f t a = ∫⁻ y in Ioo t (t + a), f y := hmap
    _ ≤ ∫⁻ y in ratBall i, f y := lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl
    _ ≤ timeMax f t * volume (ratBall i) :=
      (ENNReal.div_le_iff_le_mul (Or.inl hv₀) (Or.inl hv₁)).mp hi
    _ ≤ _ := by
      rw [mul_comm (ENNReal.ofReal (6 * a))]
      exact mul_le_mul_of_nonneg_left hvol bot_le

private theorem timeCumulative_le_lintegral_rpow {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    {q : ℝ} (hq : 1 < q) (t : ℝ) (a : ℝ) :
    timeCumulative f t a ≤
      ENNReal.ofReal a ^ (1 - 1/q) * (∫⁻ x, f x ^ q) ^ (1/q) := by
  let q' := (1 - q⁻¹)⁻¹
  have hq₀ : 0 < q := by linarith
  have hh : q.HolderConjugate q' := by
    rw [Real.holderConjugate_iff]
    simp [q', hq]
  have hm : Measurable (fun h => f (t + h)) := hf.comp (measurable_const.add measurable_id)
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioo (0 : ℝ) a)) hh.symm
    (f := fun _ => 1) (g := fun h => f (t + h))
    measurable_const.aemeasurable hm.aemeasurable
  have htrans : (∫⁻ h, f (t + h) ^ q) = ∫⁻ x, f x ^ q :=
    (measurePreserving_add_left (volume : Measure ℝ) t).lintegral_comp (hf.pow_const q)
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, setLIntegral_const, Real.volume_Ioo,
    sub_zero, one_div, q', inv_inv] at h
  simp only [one_div]
  exact h.trans (mul_le_mul_of_nonneg_left
    (ENNReal.rpow_le_rpow ((setLIntegral_le_lintegral _ _).trans_eq htrans) (by positivity)) bot_le)

private noncomputable def timePotential (α : ℝ) (f : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ h in Ioi 0, ENNReal.ofReal h ^ (α - 1) * f (t + h)

private theorem timePotential_eq_cumulative {α : ℝ} (hα : α < 1)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) (t : ℝ) :
    timePotential α f t = ENNReal.ofReal (1 - α) *
      ∫⁻ a in Ioi 0, ENNReal.ofReal a ^ (α - 2) * timeCumulative f t a := by
  let D := ENNReal.ofReal (1 - α)
  have hD : D ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hα)
  have hD' : D ≠ ∞ := ENNReal.ofReal_ne_top
  let W : ℝ → ℝ≥0∞ := fun a => ENNReal.ofReal a ^ (α - 2)
  have hW : Measurable W := measurable_id.ennreal_ofReal.pow_const _
  have hft : Measurable (fun h => f (t + h)) :=
    hf.comp (measurable_const.add measurable_id)
  let F : ℝ → ℝ → ℝ≥0∞ := fun h a => if h < a then W a * f (t + h) else 0
  have hF : Measurable (Function.uncurry F) := by
    exact ((hW.comp measurable_snd).mul (hft.comp measurable_fst)).ite
      (measurableSet_lt measurable_fst measurable_snd) measurable_const
  have hInner (h : ℝ) (hh : 0 < h) :
      (∫⁻ a in Ioi 0, F h a) = ENNReal.ofReal h ^ (α - 1) / D * f (t + h) := by
    have heq : F h = (Ioi h).indicator (fun a => W a * f (t + h)) := by
      funext a
      by_cases hh' : h < a <;> simp [F, hh']
    rw [heq, lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict_of_subset
      (Ioi_subset_Ioi hh.le), lintegral_mul_const _ hW]
    have hw := lintegral_rpow_Ioi hh (show α - 1 < 0 by linarith)
    rw [show α - 1 - 1 = α - 2 by ring, show -(α - 1) = 1 - α by ring] at hw
    exact congrArg (fun z => z * f (t + h)) hw
  have hOuter (a : ℝ) :
      (∫⁻ h in Ioi 0, F h a) = W a * timeCumulative f t a := by
    have heq : (fun h => F h a) = (Iio a).indicator (fun h => W a * f (t + h)) := by
      funext h
      by_cases hh : h < a <;> simp [F, hh]
    rw [heq, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Iio_inter_Ioi, lintegral_const_mul _ hft]
    rfl
  calc
    timePotential α f t = ∫⁻ h in Ioi 0, D * ∫⁻ a in Ioi 0, F h a := by
      unfold timePotential
      apply lintegral_congr_ae
      filter_upwards [self_mem_ae_restrict (μ := volume) measurableSet_Ioi] with h hh
      rw [hInner h hh, ← mul_assoc, ENNReal.mul_div_cancel hD hD']
    _ = D * ∫⁻ h in Ioi 0, ∫⁻ a in Ioi 0, F h a := lintegral_const_mul' _ _ hD'
    _ = D * ∫⁻ a in Ioi 0, ∫⁻ h in Ioi 0, F h a := by
      rw [lintegral_lintegral_swap hF.aemeasurable]
    _ = _ := by simp only [hOuter]; rfl

private theorem timePotential_le_split {α q : ℝ} (hq : 1 < q)
    (hα : 0 < α) (hαq : α < 1/q)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) (t : ℝ) {a : ℝ} (ha : 0 < a) :
    timePotential α f t ≤ ENNReal.ofReal (1 - α) *
      ((6 * timeMax f t) * (ENNReal.ofReal a ^ α / ENNReal.ofReal α) +
      (∫⁻ x, f x ^ q) ^ (1/q) *
        (ENNReal.ofReal a ^ (α - 1/q) / ENNReal.ofReal (1/q - α))) := by
  have hq₀ : 0 < q := by linarith
  have hα' : α < 1 := hαq.trans ((div_lt_one hq₀).mpr hq)
  let W : ℝ → ℝ≥0∞ := fun b => ENNReal.ofReal b ^ (α - 2)
  let M := timeMax f t
  let B := (∫⁻ x, f x ^ q) ^ (1/q)
  have hnear :
      (∫⁻ b in Ioc 0 a, W b * timeCumulative f t b) ≤
        (6 * M) * (ENNReal.ofReal a ^ α / ENNReal.ofReal α) := by
    have he := lintegral_rpow_Ioc ha hα
    rw [← he, ← lintegral_const_mul _ (show Measurable
      (fun b : ℝ => ENNReal.ofReal b ^ (α - 1)) from measurable_id.ennreal_ofReal.pow_const _)]
    apply lintegral_mono_ae
    filter_upwards [self_mem_ae_restrict (μ := volume) measurableSet_Ioc] with b hb
    have hb₀ : 0 < b := hb.1
    calc
      W b * timeCumulative f t b ≤ W b * (ENNReal.ofReal (6 * b) * M) :=
        mul_le_mul_of_nonneg_left (timeCumulative_le_max hf t hb₀) bot_le
      _ = (6 * M) * ENNReal.ofReal b ^ (α - 1) := by
        have hw := ENNReal.rpow_add (α - 2) 1 (ENNReal.ofReal_ne_zero_iff.mpr hb₀)
          ENNReal.ofReal_ne_top
        rw [ENNReal.rpow_one, show α - 2 + 1 = α - 1 by ring] at hw
        rw [hw, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6),
          show ENNReal.ofReal 6 = (6 : ℝ≥0∞) by norm_num]
        unfold W
        ac_rfl
  have hfar :
      (∫⁻ b in Ioi a, W b * timeCumulative f t b) ≤
        B * (ENNReal.ofReal a ^ (α - 1/q) / ENNReal.ofReal (1/q - α)) := by
    have he := lintegral_rpow_Ioi ha (sub_neg.mpr hαq)
    rw [neg_sub] at he
    rw [← he, ← lintegral_const_mul _ (show Measurable
      (fun b : ℝ => ENNReal.ofReal b ^ (α - 1/q - 1))
      from measurable_id.ennreal_ofReal.pow_const _)]
    apply lintegral_mono_ae
    filter_upwards [self_mem_ae_restrict (μ := volume) measurableSet_Ioi] with b hb
    have hb₀ : 0 < b := ha.trans hb
    calc
      W b * timeCumulative f t b ≤ W b * (ENNReal.ofReal b ^ (1 - 1/q) * B) :=
        mul_le_mul_of_nonneg_left (timeCumulative_le_lintegral_rpow hf hq t b) bot_le
      _ = B * ENNReal.ofReal b ^ (α - 1/q - 1) := by
        have hw := ENNReal.rpow_add (α - 2) (1 - 1/q)
          (ENNReal.ofReal_ne_zero_iff.mpr hb₀) ENNReal.ofReal_ne_top
        rw [show α - 2 + (1 - 1/q) = α - 1/q - 1 by ring] at hw
        rw [hw]
        unfold W
        ac_rfl
  rw [timePotential_eq_cumulative hα' hf, ← Ioc_union_Ioi_eq_Ioi ha.le,
    lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
  exact mul_le_mul_of_nonneg_left (add_le_add hnear hfar) bot_le

private noncomputable def timePotentialConst (α q : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 - α) * (6 / ENNReal.ofReal α + (ENNReal.ofReal (1/q - α))⁻¹)

private theorem timePotentialConst_pos_lt_top {α q : ℝ}
    (hq : 1 < q) (hα : 0 < α) (hαq : α < 1/q) :
    0 < timePotentialConst α q ∧ timePotentialConst α q < ∞ := by
  have hq₀ : 0 < q := by linarith
  have hα' : α < 1 := hαq.trans ((div_lt_one hq₀).mpr hq)
  have hα₀ : ENNReal.ofReal α ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hα
  have hd₀ : ENNReal.ofReal (1/q - α) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hαq)
  unfold timePotentialConst
  constructor
  · apply bot_lt_iff_ne_bot.mpr
    apply mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hα'))
    exact ne_of_gt (lt_of_lt_of_le
      (bot_lt_iff_ne_bot.mpr (ENNReal.div_ne_zero.mpr ⟨by norm_num, ENNReal.ofReal_ne_top⟩))
      le_self_add)
  · apply lt_top_iff_ne_top.mpr
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
      ⟨ENNReal.div_ne_top (by norm_num) hα₀, ENNReal.inv_ne_top.mpr hd₀⟩)

private theorem timePotential_le_powers {α q : ℝ} (hq : 1 < q)
    (hα : 0 < α) (hαq : α < 1/q)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    (hfin : (∫⁻ x, f x ^ q) < ∞) (t : ℝ) (hMtop : timeMax f t < ∞) :
    timePotential α f t ≤ timePotentialConst α q *
      (((∫⁻ x, f x ^ q) ^ (1/q)) ^ (q * α) * timeMax f t ^ (1 - q * α)) := by
  let B := (∫⁻ x, f x ^ q) ^ (1/q)
  let M := timeMax f t
  have hq₀ : 0 < q := by linarith
  have hα' : α < 1 := hαq.trans ((div_lt_one hq₀).mpr hq)
  have hBtop : B ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin.ne
  have hz (hz' : ∀ a > 0, timeCumulative f t a = 0) : timePotential α f t = 0 := by
    rw [timePotential_eq_cumulative hα' hf]
    suffices he : (∫⁻ a in Ioi 0, ENNReal.ofReal a ^ (α - 2) *
        timeCumulative f t a) = 0 by simp [he]
    rw [← lintegral_zero]
    apply lintegral_congr_ae
    filter_upwards [self_mem_ae_restrict (μ := volume) measurableSet_Ioi] with a ha
    rw [hz' a ha, mul_zero]
  by_cases hB₀ : B = 0
  · rw [hz (fun a _ => le_antisymm
      ((timeCumulative_le_lintegral_rpow hf hq t a).trans_eq
        (show ENNReal.ofReal a ^ (1 - 1/q) * B = 0 by simp [hB₀])) bot_le)]
    exact bot_le
  by_cases hM₀ : M = 0
  · rw [hz (fun a ha => le_antisymm
      ((timeCumulative_le_max hf t ha).trans_eq
        (show ENNReal.ofReal (6 * a) * M = 0 by simp [hM₀])) bot_le)]
    exact bot_le
  let z := B / M
  have hz₀ : z ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hB₀, hMtop.ne⟩
  have hztop : z ≠ ∞ := ENNReal.div_ne_top hBtop hM₀
  let A := z ^ q
  have hA₀ : A ≠ 0 := fun h => hz₀ ((ENNReal.rpow_eq_zero_iff_of_pos hq₀).mp h)
  have hAtop : A ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hq₀.le hztop
  have hAz : A ^ (1/q) = z := by
    simpa only [A, one_div] using ENNReal.rpow_rpow_inv hq₀.ne' z
  have hnear : A ^ α * M = B ^ (q * α) * M ^ (1 - q * α) := by
    change ((B / M) ^ q) ^ α * M = _
    rw [← ENNReal.rpow_mul, ENNReal.div_rpow_of_nonneg _ _ (mul_nonneg hq₀.le hα.le),
      ENNReal.rpow_sub _ _ hM₀ hMtop.ne, ENNReal.rpow_one]
    simp only [div_eq_mul_inv]
    ac_rfl
  have hfar : A ^ (α - 1/q) * B = A ^ α * M := by
    rw [ENNReal.rpow_sub _ _ hA₀ hAtop, hAz]
    calc
      (A ^ α / z) * B = (A ^ α / z) * (z * M) :=
        congrArg ((A ^ α / z) * ·) (ENNReal.div_mul_cancel hM₀ hMtop.ne).symm
      _ = A ^ α * M := by
        rw [← mul_assoc, ENNReal.div_mul_cancel hz₀ hztop]
  have h := timePotential_le_split hq hα hαq hf t (ENNReal.toReal_pos hA₀ hAtop)
  rw [ENNReal.ofReal_toReal hAtop] at h
  refine h.trans_eq ?_
  have h₁ : (6 * M) * (A ^ α / ENNReal.ofReal α) =
      (6 / ENNReal.ofReal α) * (A ^ α * M) := by
    simp only [div_eq_mul_inv]
    ac_rfl
  have h₂ : B * (A ^ (α - 1/q) / ENNReal.ofReal (1/q - α)) =
      (ENNReal.ofReal (1/q - α))⁻¹ * (A ^ (α - 1/q) * B) := by
    simp only [div_eq_mul_inv]
    ac_rfl
  change ENNReal.ofReal (1 - α) * ((6 * M) * (A ^ α / ENNReal.ofReal α) +
    B * (A ^ (α - 1/q) / ENNReal.ofReal (1/q - α))) =
      timePotentialConst α q * (B ^ (q * α) * M ^ (1 - q * α))
  rw [h₁, h₂, hfar, ← add_mul, hnear, timePotentialConst, mul_assoc]

private theorem measurable_timePotential (α : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (timePotential α f) := by
  exact Measurable.lintegral_prod_right (ν := volume.restrict (Ioi (0 : ℝ)))
    (((measurable_snd.ennreal_ofReal.pow_const (α - 1)).mul
      (hf.comp (measurable_fst.add measurable_snd))) :
        Measurable fun z : ℝ × ℝ => ENNReal.ofReal z.2 ^ (α - 1) * f (z.1 + z.2))

private theorem timePotential_lintegral_rpow (q s : ℝ) (hq : 1 < q) (hs : q < s) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C < ∞ ∧
      ∀ f : ℝ → ℝ≥0∞, Measurable f → (∃ B < ∞, ∀ x, f x ≤ B) →
        (∫⁻ t, f t ^ q) < ∞ →
        (∫⁻ t, timePotential (1/q - 1/s) f t ^ s) ^ (1/s) ≤
          C * (∫⁻ t, f t ^ q) ^ (1/q) := by
  let α : ℝ := 1/q - 1/s
  have hq₀ : 0 < q := by linarith
  have hs₀ : 0 < s := hq₀.trans hs
  have hs' : 0 < 1/s := by positivity
  have hα : 0 < α := sub_pos.mpr (one_div_lt_one_div_of_lt hq₀ hs)
  have hαq : α < 1/q := sub_lt_self _ hs'
  have hsq : (1 - q * α) * s = q := by
    dsimp [α]
    field_simp
    ring
  have he : (q * α) * s + q = s := by linarith only [hsq]
  have hes : 0 ≤ (q * α) * s := by positivity
  obtain ⟨K, hK₀, hKtop, hK⟩ := timeMax_lintegral_rpow q hq
  let D := timePotentialConst α q
  obtain ⟨hD₀, hDtop⟩ := timePotentialConst_pos_lt_top hq hα hαq
  refine ⟨D * K ^ (1/s), ?_, ?_, ?_⟩
  · exact bot_lt_iff_ne_bot.mpr (mul_ne_zero hD₀.ne'
      (fun h => hK₀.ne' ((ENNReal.rpow_eq_zero_iff_of_pos hs').mp h)))
  · exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hDtop.ne
      (ENNReal.rpow_ne_top_of_nonneg hs'.le hKtop.ne))
  intro f hf hb hfin
  let B := (∫⁻ t, f t ^ q) ^ (1/q)
  have hBq : B ^ q = ∫⁻ t, f t ^ q := by
    unfold B
    rw [← ENNReal.rpow_mul, show (1/q) * q = 1 by field_simp, ENNReal.rpow_one]
  have hpt (t : ℝ) : timePotential α f t ^ s ≤
      (D ^ s * B ^ ((q * α) * s)) * timeMax f t ^ q := by
    obtain ⟨b, hbtop, hbf⟩ := hb
    have h := timePotential_le_powers hq hα hαq hf hfin t
      ((timeMax_le_const hbf t).trans_lt hbtop)
    change timePotential α f t ≤ D * (B ^ (q * α) * timeMax f t ^ (1 - q * α)) at h
    apply (ENNReal.rpow_le_rpow h hs₀.le).trans_eq
    rw [ENNReal.mul_rpow_of_nonneg _ _ hs₀.le, ENNReal.mul_rpow_of_nonneg _ _ hs₀.le,
      ← ENNReal.rpow_mul B (q * α) s, ← ENNReal.rpow_mul (timeMax f t) (1 - q * α) s,
      hsq]
    exact (mul_assoc (D ^ s) (B ^ ((q * α) * s)) (timeMax f t ^ q)).symm
  have hi : (∫⁻ t, timePotential α f t ^ s) ≤ (D * K ^ (1/s) * B) ^ s := calc
    (∫⁻ t, timePotential α f t ^ s) ≤
        ∫⁻ t, (D ^ s * B ^ ((q * α) * s)) * timeMax f t ^ q := lintegral_mono hpt
    _ = (D ^ s * B ^ ((q * α) * s)) * ∫⁻ t, timeMax f t ^ q :=
      lintegral_const_mul _ ((measurable_timeMax f).pow_const q)
    _ ≤ (D ^ s * B ^ ((q * α) * s)) * (K * ∫⁻ t, f t ^ q) :=
      mul_le_mul_of_nonneg_left (hK f hf hb) bot_le
    _ = (D ^ s * B ^ ((q * α) * s)) * (K * B ^ q) :=
      congrArg (fun z => (D ^ s * B ^ ((q * α) * s)) * (K * z)) hBq.symm
    _ = (D * K ^ (1/s) * B) ^ s := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hs₀.le, ENNReal.mul_rpow_of_nonneg _ _ hs₀.le,
        ← ENNReal.rpow_mul K (1/s) s, show (1/s) * s = 1 by field_simp, ENNReal.rpow_one]
      have hB := ENNReal.rpow_add_of_nonneg (x := B) ((q * α) * s) q hes hq₀.le
      rw [he] at hB
      rw [hB]
      ac_rfl
  change (∫⁻ t, timePotential α f t ^ s) ^ (1/s) ≤ D * K ^ (1/s) * B
  exact (ENNReal.rpow_le_rpow hi hs'.le).trans_eq
    (by simpa only [one_div] using ENNReal.rpow_rpow_inv hs₀.ne' (D * K ^ (1/s) * B))

open scoped ContDiff

private theorem finite_le_contDiff_infty (n : ℕ) : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω) :=
  WithTop.coe_le_coe.mpr le_top

private noncomputable def restrictSpaceJet (d n : ℕ) :
    ((ℝ × Space d) [×n]→L[ℝ] ℝ) →L[ℝ] (Space d [×n]→L[ℝ] ℝ) :=
  ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _ => ContinuousLinearMap.inr ℝ ℝ (Space d))

private theorem spaceJet_eq {d : ℕ} {u : ℝ × Space d → ℝ} (hu : ContDiff ℝ ∞ u)
    (n : ℕ) (t : ℝ) (x : Space d) :
    iteratedFDeriv ℝ n (fun y => u (t, y)) x =
      restrictSpaceJet d n (iteratedFDeriv ℝ n u (t, x)) := by
  let v : ℝ × Space d → ℝ := fun z => u ((t, 0) + z)
  let L := ContinuousLinearMap.inr ℝ ℝ (Space d)
  have hv : ContDiff ℝ ∞ v :=
    hu.comp (contDiff_const.add contDiff_id)
  have he : (fun y => u (t, y)) = v ∘ L := by
    funext y
    simp [v, L, Prod.mk_add_mk]
  rw [he, L.iteratedFDeriv_comp_right hv x (finite_le_contDiff_infty n)]
  change (iteratedFDeriv ℝ n (fun z => u ((t, 0) + z)) (L x)).compContinuousLinearMap
    (fun _ => L) = _
  rw [iteratedFDeriv_comp_add_left]
  simp [L, restrictSpaceJet, Prod.mk_add_mk]

private theorem continuous_spaceJet {d : ℕ} {u : ℝ × Space d → ℝ} (hu : ContDiff ℝ ∞ u)
    (n : ℕ) : Continuous (fun z : ℝ × Space d => iteratedFDeriv ℝ n (fun y => u (z.1, y)) z.2) := by
  simp only [spaceJet_eq hu, Prod.mk.eta]
  exact (restrictSpaceJet d n).continuous.comp
    (hu.continuous_iteratedFDeriv (finite_le_contDiff_infty n))

private noncomputable def hessianCoords (d : ℕ) :
    (Space d [×2]→L[ℝ] ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d × Fin d) where
  toFun f := WithLp.toLp 2 (fun ij =>
    f ![EuclideanSpace.basisFun (Fin d) ℝ ij.1, EuclideanSpace.basisFun (Fin d) ℝ ij.2])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem hessianCoords_injective (d : ℕ) : Function.Injective (hessianCoords d) := by
  intro f g he
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ => (EuclideanSpace.basisFun (Fin d) ℝ).toBasis)
  intro v
  have hv : (fun i => EuclideanSpace.basisFun (Fin d) ℝ (v i)) =
      ![EuclideanSpace.basisFun (Fin d) ℝ (v 0), EuclideanSpace.basisFun (Fin d) ℝ (v 1)] := by
    funext i
    fin_cases i <;> rfl
  change f (fun i => EuclideanSpace.basisFun (Fin d) ℝ (v i)) =
    g (fun i => EuclideanSpace.basisFun (Fin d) ℝ (v i))
  rw [hv]
  exact congrArg (fun z : EuclideanSpace ℝ (Fin d × Fin d) => z (v 0, v 1)) he

private theorem exists_norm_le_hessianCoords (d : ℕ) :
    ∃ K : ℝ≥0, 0 < K ∧
      ∀ f : Space d [×2]→L[ℝ] ℝ, ‖f‖ ≤ K * ‖hessianCoords d f‖ := by
  let := FiniteDimensional.of_injective (hessianCoords d) (hessianCoords_injective d)
  obtain ⟨K, hK, h⟩ := (hessianCoords d).injective_iff_antilipschitz.mp (hessianCoords_injective d)
  exact ⟨K, hK, fun f => by simpa only [map_zero, dist_zero_right] using h.le_mul_dist f 0⟩

private theorem continuous_spatialHessian {d : ℕ} {u : ℝ × Space d → ℝ} (hu : ContDiff ℝ ∞ u) :
    Continuous (fun z : ℝ × Space d => spatialHessian u z.1 z.2) := by
  let := FiniteDimensional.of_injective (hessianCoords d) (hessianCoords_injective d)
  exact (hessianCoords d).continuous_of_finiteDimensional.comp (continuous_spaceJet hu 2)

private theorem continuous_spatialGradient {d : ℕ} {u : ℝ × Space d → ℝ} (hu : ContDiff ℝ ∞ u) :
    Continuous (fun z : ℝ × Space d => gradient (fun y => u (z.1, y)) z.2) := by
  let L := (InnerProductSpace.toDual ℝ (Space d)).symm
  let E := continuousMultilinearCurryFin1 ℝ (Space d) ℝ
  have he (v : Space d → ℝ) (x : Space d) : E (iteratedFDeriv ℝ 1 v x) = fderiv ℝ v x := by
    ext1 w
    simp [E, iteratedFDeriv_one_apply]
  change Continuous (fun z : ℝ × Space d => L (fderiv ℝ (fun y => u (z.1, y)) z.2))
  simp only [← he]
  exact L.continuous.comp (E.continuous.comp (continuous_spaceJet hu 1))

private theorem norm_fderiv_gradient_le {d : ℕ} {v : Space d → ℝ} (hv : ContDiff ℝ ∞ v)
    (x : Space d) :
    ‖fderiv ℝ (gradient v) x‖ ≤ ‖iteratedFDeriv ℝ 2 v x‖ := by
  let L : (Space d →L[ℝ] ℝ) →L[ℝ] Space d :=
    (InnerProductSpace.toDual ℝ (Space d)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hd : DifferentiableAt ℝ (fderiv ℝ v) x :=
    (hv.fderiv_right (m := 1)
      (by simpa only [one_add_one_eq_two, Nat.cast_ofNat] using finite_le_contDiff_infty 2)).differentiable
        (by norm_num) x
  change ‖fderiv ℝ (L ∘ fderiv ℝ v) x‖ ≤ _
  rw [fderiv_comp x L.differentiableAt hd, L.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun y => ?_)
  change ‖(InnerProductSpace.toDual ℝ (Space d)).symm (fderiv ℝ (fderiv ℝ v) x y)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
  exact (fderiv ℝ (fderiv ℝ v) x).le_opNorm y

private theorem spatialHessian_eq_zero_off_cylinder {d : ℕ} {u : ℝ × Space d → ℝ}
    (hu : ContDiff ℝ ∞ u) (hs : tsupport u ⊆ cylinder d)
    {t : ℝ} {x : Space d} (hz : (t, x) ∉ cylinder d) :
    spatialHessian u t x = 0 := by
  have he : iteratedFDeriv ℝ 2 u (t, x) = 0 :=
    Function.notMem_support.mp (fun h => hz (hs (support_iteratedFDeriv_subset 2 h)))
  change hessianCoords d (iteratedFDeriv ℝ 2 (fun y => u (t, y)) x) = 0
  rw [spaceJet_eq hu, he, map_zero, map_zero]

private theorem compactSupport_spatialHessian {d : ℕ} {u : ℝ × Space d → ℝ}
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    HasCompactSupport (fun z : ℝ × Space d => spatialHessian u z.1 z.2) := by
  have he : (fun z : ℝ × Space d => spatialHessian u z.1 z.2) =
      (hessianCoords d ∘ restrictSpaceJet d 2) ∘ iteratedFDeriv ℝ 2 u := by
    funext z
    rcases z with ⟨t, x⟩
    change hessianCoords d (iteratedFDeriv ℝ 2 (fun y => u (t, y)) x) = _
    rw [spaceJet_eq hu]
    rfl
  rw [he]
  exact (hc.iteratedFDeriv 2).comp_left (by simp)

private theorem measurable_section_lpNorm {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {F : ℝ × Space d → E} (hF : Continuous F) {p : ℝ} (hp : 0 < p) (μ : Measure (Space d))
    [SFinite μ] : Measurable (fun t => lpNorm (fun x => F (t, x)) (ENNReal.ofReal p) μ) := by
  have hm : Measurable (fun t : ℝ => ∫⁻ x, ‖F (t, x)‖ₑ ^ p ∂μ) :=
    (hF.enorm.measurable.pow_const p).lintegral_prod_right'
  have he (t : ℝ) : lpNorm (fun x => F (t, x)) (ENNReal.ofReal p) μ =
      ((∫⁻ x, ‖F (t, x)‖ₑ ^ p ∂μ) ^ (1/p)).toReal := by
    have hc : Continuous (fun x => F (t, x)) :=
      hF.comp (continuous_const.prodMk continuous_id)
    rw [← toReal_eLpNorm hc.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_enorm_toReal
        (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
  simp only [he]
  exact (hm.pow_const (1/p)).ennreal_toReal

private theorem memLp_section_lpNorm {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {F : ℝ × Space d → E} (hF : Continuous F) (hK : ∃ K : ℝ, ∀ z, ‖F z‖ ≤ K)
    {p : ℝ} (hp : 0 < p) (μ : Measure (Space d)) (ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (q : ℝ≥0∞) :
    MemLp (fun t => lpNorm (fun x => F (t, x)) (ENNReal.ofReal p) μ) q ν := by
  obtain ⟨K, hK⟩ := hK
  have hmem := measurable_section_lpNorm hF hp μ
  apply MemLp.of_bound hmem.aestronglyMeasurable
    (lpNorm (fun _ : Space d => K) (ENNReal.ofReal p) μ)
  apply Eventually.of_forall
  intro t
  rw [Real.norm_of_nonneg lpNorm_nonneg]
  apply lpNorm_mono_real (memLp_const _)
  exact fun x => hK (t, x)

private theorem continuous_spatialHessian_slice {d : ℕ} {u : ℝ × Space d → ℝ}
    (hu : ContDiff ℝ ∞ u) (t : ℝ) : Continuous (spatialHessian u t) := by
  have htx : Continuous (fun x : Space d => (t, x)) := continuous_const.prodMk continuous_id
  change Continuous ((fun z : ℝ × Space d => @spatialHessian d u z.1 z.2) ∘ (fun x : Space d => (t,x)))
  exact (@continuous_spatialHessian d u hu).comp htx

set_option maxHeartbeats 3500000 in
private theorem same_time_exponent (d : ℕ) (hd : 0 < d) (p q r : ℝ)
    (hp : 1 < p) (hpr : p ≤ r) (hscale : (d : ℝ)/p = 1 + (d : ℝ)/r) :
    ∃ C : ℝ, 0 < C ∧
      ∀ u : ℝ × Space d → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
        tsupport u ⊆ cylinder d →
        mixedNorm r q (fun t x => gradient (fun y => u (t, y)) x) ≤
          C * mixedNorm p q (spatialHessian u) := by
  have hp₀ : 0 < p := by linarith
  have hr₀ : 0 < r := hp₀.trans_le hpr
  let P := p.toNNReal
  let R := r.toNNReal
  let μ : Measure (Space d) := volume.restrict (Metric.ball 0 1)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  let ν : Measure ℝ := volume.restrict (Ioo 0 1)
  obtain ⟨K, hK₀, hK⟩ := exists_norm_le_hessianCoords d
  let A := eLpNormLESNormFDerivOfEqInnerConst (volume : Measure (Space d)) p
  let C : ℝ≥0 := A * K + 1
  have hC : 0 < (C : ℝ) := by change 0 < ((A : ℝ) * K + 1); positivity
  refine ⟨C, hC, ?_⟩
  intro u hu huc hs
  have hH := continuous_spatialHessian hu
  have hHmem := memLp_section_lpNorm hH
    (hH.bounded_above_of_compact_support (compactSupport_spatialHessian hu huc)) hp₀ μ ν
    (ENNReal.ofReal q)
  let H := fun t => lpNorm (spatialHessian u t) (ENNReal.ofReal p) μ
  let G := fun t => lpNorm (gradient (fun y => u (t, y))) (ENNReal.ofReal r) μ
  have hlp (t : ℝ) : G t ≤ (C : ℝ) * H t := by
    let v : Space d → ℝ := fun x => u (t, x)
    have hv : ContDiff ℝ ∞ v := hu.comp (contDiff_const.prodMk contDiff_id)
    have hcv : HasCompactSupport v := by
      apply HasCompactSupport.intro' (isCompact_closedBall (0 : Space d) 1)
        Metric.isClosed_closedBall
      intro x hx
      apply Function.notMem_support.mp
      exact fun h => hx (Metric.ball_subset_closedBall (hs (subset_closure h)).2)
    let L : (Space d →L[ℝ] ℝ) →L[ℝ] Space d :=
      (InnerProductSpace.toDual ℝ (Space d)).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hvG : ContDiff ℝ 1 (gradient v) :=
      L.contDiff.comp (hv.fderiv_right
        (by simpa only [one_add_one_eq_two, Nat.cast_ofNat] using finite_le_contDiff_infty 2))
    have hcG : HasCompactSupport (gradient v) := (hcv.fderiv (𝕜 := ℝ)).comp_left L.map_zero
    have hSob := eLpNorm_le_eLpNorm_fderiv_of_eq_inner volume hvG hcG (p := P) (p' := R)
      (by exact_mod_cast (show 1 ≤ (P : ℝ) by simpa [P, hp₀.le] using hp.le))
      (by rwa [finrank_euclideanSpace_fin])
      (by
        rw [finrank_euclideanSpace_fin]
        simp only [NNReal.coe_inv, P, R, Real.coe_toNNReal _ hp₀.le, Real.coe_toNNReal _ hr₀.le]
        have hd₀ : (0 : ℝ) < d := by exact_mod_cast hd
        apply mul_left_cancel₀ hd₀.ne' (b := r⁻¹) (c := p⁻¹ - (d : ℝ)⁻¹)
        rw [mul_sub, mul_inv_cancel₀ hd₀.ne', ← div_eq_mul_inv, ← div_eq_mul_inv]
        linarith)
    have hP : (P : ℝ≥0∞) = ENNReal.ofReal p := rfl
    have hR : (R : ℝ≥0∞) = ENNReal.ofReal r := rfl
    rw [hP, hR, show (P : ℝ) = p from Real.coe_toNNReal _ hp₀.le] at hSob
    have hsH : (spatialHessian u t).support ⊆ Metric.ball 0 1 := by
      intro x hx
      by_contra hn
      exact hx (spatialHessian_eq_zero_off_cylinder hu hs (fun h => hn h.2))
    have hdH : eLpNorm (fderiv ℝ (gradient v)) (ENNReal.ofReal p) volume ≤
        (K : ℝ≥0∞) * eLpNorm (spatialHessian u t) (ENNReal.ofReal p) μ := by
      rw [show μ = volume.restrict (Metric.ball (0 : Space d) 1) from rfl,
        eLpNorm_restrict_eq_of_support_subset hsH]
      apply eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul _ (ENNReal.ofReal p)
      apply Eventually.of_forall
      intro x
      exact_mod_cast (norm_fderiv_gradient_le hv x).trans (hK _)
    have hE := (eLpNorm_mono_measure (p := ENNReal.ofReal r) (ν := μ)
      (gradient v) Measure.restrict_le_self).trans
      (hSob.trans (mul_le_mul_of_nonneg_left hdH bot_le))
    have hH' := continuous_spatialHessian_slice hu t
    have hHb : MemLp (spatialHessian u t) (ENNReal.ofReal p) μ := by
      obtain ⟨B, hB⟩ := hH.bounded_above_of_compact_support
        (compactSupport_spatialHessian hu huc)
      exact MemLp.of_bound hH'.aestronglyMeasurable B (Eventually.of_forall fun x => hB (t, x))
    have hE' := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hHb.eLpNorm_ne_top)) hE
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
      toReal_eLpNorm hvG.continuous.aestronglyMeasurable, toReal_eLpNorm hH'.aestronglyMeasurable] at hE'
    change G t ≤ (C : ℝ) * H t
    exact hE'.trans (by change (A : ℝ) * (K * H t) ≤ ((A : ℝ) * K + 1) * H t
                        linarith only [show 0 ≤ H t from lpNorm_nonneg])
  change lpNorm G (ENNReal.ofReal q) ν ≤ (C : ℝ) * lpNorm H (ENNReal.ofReal q) ν
  calc
    _ ≤ lpNorm ((C : ℝ) • H) (ENNReal.ofReal q) ν := by
      apply lpNorm_mono_real (hHmem.const_smul _)
      intro t
      rw [Real.norm_of_nonneg (show 0 ≤ G t from lpNorm_nonneg)]
      exact hlp t
    _ = _ := by
      rw [lpNorm_const_smul]
      change ‖(C : ℝ)‖ * _ = _
      rw [Real.norm_of_nonneg hC.le]

private theorem timeDeriv_eq {d : ℕ} {u : ℝ × Space d → ℝ}
    (hu : ContDiff ℝ ∞ u) (t : ℝ) (x : Space d) :
    deriv (fun τ => u (τ, x)) t = fderiv ℝ u (t, x) (1, 0) := by
  have hu' := (hu.differentiable (by norm_num) (t, x)).hasFDerivAt
  have htx : HasDerivAt (fun τ : ℝ => (τ, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact (hu'.comp_hasDerivAt t htx).deriv

private theorem contDiff_timeDeriv {d : ℕ} {u : ℝ × Space d → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ 1 (fun z : ℝ × Space d => deriv (fun τ => u (τ, z.2)) z.1) := by
  simp only [timeDeriv_eq hu, Prod.mk.eta]
  exact (hu.fderiv_right
    (by simpa only [one_add_one_eq_two, Nat.cast_ofNat] using finite_le_contDiff_infty 2)).clm_apply
      contDiff_const

private theorem compactSupport_timeDeriv {d : ℕ} {u : ℝ × Space d → ℝ}
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    HasCompactSupport (fun z : ℝ × Space d => deriv (fun τ => u (τ, z.2)) z.1) := by
  simp only [timeDeriv_eq hu, Prod.mk.eta]
  exact hc.fderiv_apply (𝕜 := ℝ) (1, 0)

private theorem timeDeriv_eq_zero_off_cylinder {d : ℕ} {u : ℝ × Space d → ℝ}
    (hu : ContDiff ℝ ∞ u) (hs : tsupport u ⊆ cylinder d)
    {t : ℝ} {x : Space d} (hz : (t, x) ∉ cylinder d) :
    deriv (fun τ => u (τ, x)) t = 0 := by
  rw [timeDeriv_eq hu, fderiv_of_notMem_tsupport ℝ (fun h => hz (hs h))]
  rfl

private theorem spaceFDeriv_apply {d : ℕ} {u : ℝ × Space d → ℝ}
    (hu : ContDiff ℝ ∞ u) (t : ℝ) (x e : Space d) :
    fderiv ℝ (fun y => u (t, y)) x e = fderiv ℝ u (t, x) (0, e) := by
  have h := congrArg (fun L : Space d [×1]→L[ℝ] ℝ => L (fun _ => e))
    (spaceJet_eq hu 1 t x)
  change iteratedFDeriv ℝ 1 (fun y => u (t, y)) x (fun _ => e) =
    iteratedFDeriv ℝ 1 u (t, x) (fun _ => (0, e)) at h
  simpa only [iteratedFDeriv_one_apply] using h


private theorem firstPartial_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (e z : E) :
    HasFDerivAt (fun w => fderiv ℝ u w e)
      ((ContinuousLinearMap.apply ℝ ℝ e).comp (fderiv ℝ (fderiv ℝ u) z)) z := by
  have hdiff : ContDiff ℝ 1 (fderiv ℝ u) :=
    hu.fderiv_right (by simpa only [one_add_one_eq_two, Nat.cast_ofNat] using finite_le_contDiff_infty 2)
  exact (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp z
    (hdiff.differentiable (by norm_num) z).hasFDerivAt

private theorem firstPartial_continuous_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} (hu : ContDiff ℝ ∞ u) : Continuous (fderiv ℝ (fderiv ℝ u)) := by
  have hf : ContDiff ℝ 2 (fderiv ℝ u) :=
    hu.fderiv_right (by simpa only [show (2 : ℕ∞ω) + 1 = 3 by decide, Nat.cast_ofNat]
      using finite_le_contDiff_infty 3)
  exact hf.continuous_fderiv (by norm_num)

private theorem spaceSecond_apply {d : ℕ} {u : ℝ × Space d → ℝ}
    (hu : ContDiff ℝ ∞ u) (t : ℝ) (x y e : Space d) :
    fderiv ℝ (fderiv ℝ u) (t, x) (0, y) (0, e) =
      fderiv ℝ (fderiv ℝ (fun w => u (t, w))) x y e := by
  have hp (w : Space d) : HasFDerivAt (fun w' : Space d => (t, w'))
      (ContinuousLinearMap.inr ℝ ℝ (Space d)) w := by
    simpa only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add]
      using (ContinuousLinearMap.inr ℝ ℝ (Space d)).hasFDerivAt.const_add (t, 0)
  have he (w : Space d) : fderiv ℝ (fun z => u (t, z)) w e = fderiv ℝ u (t, w) (0, e) :=
    spaceFDeriv_apply hu t w e
  have h₁ : HasFDerivAt (fun w : Space d => fderiv ℝ u (t, w) (0, e))
      (((ContinuousLinearMap.apply ℝ ℝ (0, e)).comp
        (fderiv ℝ (fderiv ℝ u) (t, x))).comp (ContinuousLinearMap.inr ℝ ℝ (Space d))) x :=
    (firstPartial_hasFDerivAt hu (0, e) (t, x)).comp x (hp x)
  have hv : ContDiff ℝ ∞ (fun w : Space d => u (t, w)) := by
    have htx : ContDiff ℝ ∞ (fun w : Space d => (t,w)) := contDiff_const.prodMk contDiff_id
    exact hu.comp htx
  have h₂ := firstPartial_hasFDerivAt hv e x
  rw [funext he] at h₂
  exact congrArg (fun l : Space d →L[ℝ] ℝ => l y) (h₁.unique h₂)

private theorem spaceSecond_bound {d : ℕ} {u : ℝ × Space d → ℝ}
    (hu : ContDiff ℝ ∞ u) {L : ℝ≥0}
    (hL : ∀ f : Space d [×2]→L[ℝ] ℝ, ‖f‖ ≤ L * ‖hessianCoords d f‖)
    (t : ℝ) (x y e : Space d) :
    ‖fderiv ℝ (fderiv ℝ u) (t, x) (0, y) (0, e)‖ ≤
      L * ‖spatialHessian u t x‖ * ‖y‖ * ‖e‖ := by
  let v : Space d → ℝ := fun w => u (t, w)
  rw [spaceSecond_apply hu]
  have hn : ‖fderiv ℝ (fderiv ℝ v) x‖ = ‖iteratedFDeriv ℝ 2 v x‖ := by
    rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
  have h := (fderiv ℝ (fderiv ℝ v) x y).le_opNorm e
  exact h.trans (mul_le_mul_of_nonneg_right
    (((fderiv ℝ (fderiv ℝ v) x).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (hn.trans_le (hL _)) (norm_nonneg y))) (norm_nonneg e))

private theorem spatial_mul_derivative_ibp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [Measure.IsAddHaarMeasure μ] {φ g : E → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hg : ContDiff ℝ 1 g) (e : E) :
    (∫ y, φ y * fderiv ℝ g y e ∂μ) = -∫ y, fderiv ℝ φ y e * g y ∂μ := by
  have h₁ : Continuous (fun y => fderiv ℝ φ y e) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h₂ : Continuous (fun y => fderiv ℝ g y e) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((h₁.mul hg.continuous).integrable_of_hasCompactSupport ((hc.fderiv_apply (𝕜 := ℝ) e).mul_right))
    ((hφ.continuous.mul h₂).integrable_of_hasCompactSupport hc.mul_right)
    ((hφ.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_right)
    (fun y _ => hφ.differentiable one_ne_zero y) (fun y _ => hg.differentiable one_ne_zero y)

private theorem parabolic_scale_ibp {d : ℕ} {u : ℝ × Space d → ℝ}
    (hu : ContDiff ℝ ∞ u) {φ : Space d → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (t a : ℝ) (x e : Space d) :
    (∫ y, φ y * (2 * a * fderiv ℝ (fderiv ℝ u) (t+a^2, x+a • y) (1, 0) (0, e))) =
      -(∫ y, 2 * fderiv ℝ φ y e * deriv (fun τ => u (τ, x+a • y)) (t+a^2)) := by
  let T : Space d → ℝ := fun y => deriv (fun τ => u (τ, x+a • y)) (t+a^2)
  let Z : Space d → ℝ × Space d := fun y => (t+a^2, x+a • y)
  have hZ : ContDiff ℝ 1 Z := by dsimp [Z]; fun_prop
  have hT : ContDiff ℝ 1 T := (contDiff_timeDeriv hu).comp hZ
  have hDZ (y : Space d) : HasFDerivAt Z (a • ContinuousLinearMap.inr ℝ ℝ (Space d)) y := by
    simpa only [Z, smul_apply, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, Prod.smul_mk, smul_zero,
      add_zero, zero_add] using
      ((a • ContinuousLinearMap.inr ℝ ℝ (Space d)).hasFDerivAt.const_add (t+a^2, x))
  have ht (y : Space d) : fderiv ℝ T y e =
      a * fderiv ℝ (fderiv ℝ u) (Z y) (1, 0) (0, e) := by
    have h := (firstPartial_hasFDerivAt hu (1, 0) (Z y)).comp y (hDZ y)
    have he : (fun v : Space d => fderiv ℝ u (Z v) (1, 0)) = T := by
      funext v
      exact (timeDeriv_eq hu _ _).symm
    change HasFDerivAt (fun v : Space d => fderiv ℝ u (Z v) (1,0)) _ y at h
    rw [he] at h
    rw [h.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      smul_apply, ContinuousLinearMap.inr_apply, map_smul,
      smul_eq_mul]
    congr 1
    exact (hu.contDiffAt (x := Z y)).isSymmSndFDerivAt (by simpa using finite_le_contDiff_infty 2) (0,e) (1,0)
  have he₁ (y : Space d) : φ y * (2 * a * fderiv ℝ (fderiv ℝ u) (Z y) (1,0) (0,e)) =
      2 * (φ y * fderiv ℝ T y e) := by rw [ht]; ring
  have he₂ (y : Space d) : 2 * fderiv ℝ φ y e * T y = 2 * (fderiv ℝ φ y e * T y) := by ring
  change (∫ y, φ y * (2 * a * fderiv ℝ (fderiv ℝ u) (Z y) (1,0) (0,e))) =
    - (∫ y, 2 * fderiv ℝ φ y e * T y)
  simp_rw [he₁, he₂, integral_const_mul, spatial_mul_derivative_ibp hφ hc hT e, mul_neg]

private noncomputable abbrev scaleMeasure : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

private noncomputable abbrev averagingMeasure (d : ℕ) : Measure (Space d) :=
  volume.restrict (Metric.closedBall 0 1)

private theorem integrable_averaging_rectangle {d : ℕ} {F : ℝ × Space d → ℝ}
    (hF : Continuous F) : Integrable F (scaleMeasure.prod (averagingMeasure d)) := by
  change Integrable F ((volume.restrict (Ioo (0 : ℝ) 1)).prod
    (volume.restrict (Metric.closedBall (0 : Space d) 1)))
  rw [Measure.prod_restrict]
  exact (hF.continuousOn.integrableOn_compact
    (isCompact_Icc.prod (isCompact_closedBall (0 : Space d) 1))
    (μ := (volume : Measure ℝ).prod (volume : Measure (Space d)))).mono_set
    (prod_mono Ioo_subset_Icc_self Subset.rfl)

private theorem parabolic_curve_hasDerivAt {d : ℕ} (t a : ℝ) (x y : Space d) :
    HasDerivAt (fun b : ℝ => (t + b^2, x + b • y)) (2*a, y) a := by
  have h₁ : HasDerivAt (fun b : ℝ => t + b^2) (2*a) a := by
    simpa using (hasDerivAt_pow 2 a).const_add t
  have h₂ : HasDerivAt (fun b : ℝ => x + b • y) y a := by
    simpa using ((hasDerivAt_id a).smul_const y).const_add x
  exact h₁.prodMk h₂

private theorem parabolic_averaging {d : ℕ} :
    ∃ K L : ℝ, 0 < K ∧ 0 < L ∧
      ∀ (u : ℝ × Space d → ℝ), ContDiff ℝ ∞ u → tsupport u ⊆ cylinder d →
        ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : Space d,
          ‖gradient (fun y => u (t,y)) x‖ ≤
            ∫ a, (∫ y, (K * ‖deriv (fun τ => u (τ,x+a • y)) (t+a^2)‖ +
              L * ‖spatialHessian u (t+a^2) (x+a • y)‖) ∂averagingMeasure d) ∂scaleMeasure := by
  let bump : ContDiffBump (0 : Space d) := ⟨1/2, 1, by norm_num, by norm_num⟩
  let φ : Space d → ℝ := bump.normed volume
  have hφ : ContDiff ℝ 1 φ := bump.contDiff_normed
  have hcφ : HasCompactSupport φ := bump.hasCompactSupport_normed
  have hsup : tsupport φ = Metric.closedBall 0 1 := bump.tsupport_normed_eq
  have hφ₀ (y : Space d) : 0 ≤ φ y := bump.nonneg_normed y
  have hiφ : (∫ y, φ y ∂averagingMeasure d) = 1 := by
    change (∫ y in Metric.closedBall (0 : Space d) 1, φ y) = 1
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact bump.integral_normed
    · intro y hy
      exact image_eq_zero_of_notMem_tsupport (by rwa [hsup])
  obtain ⟨B, hB⟩ := hφ.continuous.bounded_above_of_compact_support hcφ
  obtain ⟨D, hD⟩ := (hφ.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hcφ.fderiv (𝕜 := ℝ))
  obtain ⟨H, hH₀, hH⟩ := exists_norm_le_hessianCoords d
  let K : ℝ := 2 * |D| + 1
  let L : ℝ := |B| * H + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨K, L, hK, hL, ?_⟩
  intro u hu hs t ht x
  let Z : ℝ × Space d → ℝ × Space d := fun z => (t + z.1^2, x + z.1 • z.2)
  let T : ℝ × Space d → ℝ := fun z => deriv (fun τ => u (τ,z.2)) z.1
  let F : ℝ × Space d → ℝ := fun z =>
    K * ‖T (Z z)‖ + L * ‖spatialHessian u (Z z).1 (Z z).2‖
  have hZ : Continuous Z := by dsimp [Z]; fun_prop
  have hT : Continuous T := (contDiff_timeDeriv hu).continuous
  have hHc : Continuous (fun z : ℝ × Space d => spatialHessian u z.1 z.2) :=
    continuous_spatialHessian hu
  have hF : Continuous F := (continuous_const.mul (hT.comp hZ).norm).add
    (continuous_const.mul (hHc.comp hZ).norm)
  have hF₀ (z : ℝ × Space d) : 0 ≤ F z := by dsimp [F]; positivity
  have hFi := integrable_averaging_rectangle hF
  change ‖gradient (fun y => u (t,y)) x‖ ≤
    ∫ a, (∫ y, F (a,y) ∂averagingMeasure d) ∂scaleMeasure
  change ‖(InnerProductSpace.toDual ℝ (Space d)).symm
    (fderiv ℝ (fun y => u (t,y)) x)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  apply ContinuousLinearMap.opNorm_le_bound _
    (integral_nonneg fun a => integral_nonneg fun y => hF₀ (a,y))
  intro e
  let A : ℝ × Space d → ℝ := fun z =>
    φ z.2 * (2 * z.1 * fderiv ℝ (fderiv ℝ u) (Z z) (1,0) (0,e))
  let B' : ℝ × Space d → ℝ := fun z =>
    φ z.2 * fderiv ℝ (fderiv ℝ u) (Z z) (0,z.2) (0,e)
  let D' : ℝ × Space d → ℝ := fun z =>
    2 * fderiv ℝ φ z.2 e * T (Z z)
  have hU := (firstPartial_continuous_deriv hu).comp hZ
  have hφc := hφ.continuous.comp (continuous_snd : Continuous (Prod.snd : ℝ × Space d → Space d))
  have hA : Continuous A := hφc.mul
    ((continuous_const.mul continuous_fst).mul ((hU.clm_apply continuous_const).clm_apply continuous_const))
  have hB' : Continuous B' := hφc.mul
    ((hU.clm_apply (continuous_const.prodMk continuous_snd)).clm_apply continuous_const)
  have hD' : Continuous D' := (continuous_const.mul
    (((hφ.continuous_fderiv one_ne_zero).comp continuous_snd).clm_apply continuous_const)).mul (hT.comp hZ)
  have hFTC (y : Space d) :
      (∫ a, (A + B') (a,y) ∂scaleMeasure) = -(φ y * fderiv ℝ u (t,x) (0,e)) := by
    let g : ℝ → ℝ := fun a => φ y * fderiv ℝ u (Z (a,y)) (0,e)
    have hg (a : ℝ) : HasDerivAt g ((A+B') (a,y)) a := by
      have h := (firstPartial_hasFDerivAt hu (0,e) (Z (a,y))).comp_hasDerivAt a
        (parabolic_curve_hasDerivAt t a x y)
      have hh : HasDerivAt g
          (φ y * fderiv ℝ (fderiv ℝ u) (Z (a,y)) (2*a,y) (0,e)) a := h.const_mul (φ y)
      convert hh using 1
      simp only [Pi.add_apply, A, B']
      have he : ((2*a, y) : ℝ × Space d) = (2*a) • ((1,0) : ℝ × Space d) + (0,y) := by
        simp
      rw [he, map_add, map_smul]
      try simp only [ContinuousLinearMap.add_apply, smul_apply, smul_eq_mul]
      ring
    have hi : Continuous (fun a : ℝ => (A+B') (a,y)) :=
      (hA.add hB').comp (continuous_id.prodMk continuous_const)
    have h1 : g 1 = 0 := by
      have hh : Z (1,y) ∉ tsupport u := fun h =>
        (not_lt_of_ge (show 1 ≤ (Z (1,y)).1 by dsimp [Z]; nlinarith [ht.1])) (hs h).1.2
      simp [g, fderiv_of_notMem_tsupport ℝ hh]
    have h0 : g 0 = φ y * fderiv ℝ u (t,x) (0,e) := by simp [g, Z]
    have hi' := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun a _ => hg a) (hi.intervalIntegrable 0 1)
    rwa [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, h1, h0,
      zero_sub] at hi'
  have hIBP (a : ℝ) :
      (∫ y, A (a,y) ∂averagingMeasure d) = -(∫ y, D' (a,y) ∂averagingMeasure d) := by
    change (∫ y in Metric.closedBall (0 : Space d) 1, A (a,y)) =
      -(∫ y in Metric.closedBall (0 : Space d) 1, D' (a,y))
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact parabolic_scale_ibp hu hφ hcφ t a x e
    · intro y hy
      have hz : fderiv ℝ φ y = 0 := fderiv_of_notMem_tsupport ℝ (by rwa [hsup])
      simp [D', hz]
    · intro y hy
      have hz : φ y = 0 := image_eq_zero_of_notMem_tsupport (by rwa [hsup])
      simp [A, hz]
  have hsplit (a : ℝ) :
      (∫ y, (A+B') (a,y) ∂averagingMeasure d) =
        -(∫ y, (D'-B') (a,y) ∂averagingMeasure d) := by
    have hy : Continuous (fun y : Space d => (a,y)) := continuous_const.prodMk continuous_id
    have hAi : Integrable (fun y => A (a,y)) (averagingMeasure d) :=
      (hA.comp hy).continuousOn.integrableOn_compact
      (μ := (volume : Measure (Space d))) (isCompact_closedBall (0 : Space d) 1)
    have hBi : Integrable (fun y => B' (a,y)) (averagingMeasure d) :=
      (hB'.comp hy).continuousOn.integrableOn_compact
      (μ := (volume : Measure (Space d))) (isCompact_closedBall (0 : Space d) 1)
    have hDi : Integrable (fun y => D' (a,y)) (averagingMeasure d) :=
      (hD'.comp hy).continuousOn.integrableOn_compact
      (μ := (volume : Measure (Space d))) (isCompact_closedBall (0 : Space d) 1)
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [integral_add hAi hBi, integral_sub hDi hBi, hIBP]
    ring
  have hid : fderiv ℝ u (t,x) (0,e) =
      ∫ a, (∫ y, (D'-B') (a,y) ∂averagingMeasure d) ∂scaleMeasure := by
    have hh := integral_integral_swap (f := fun a y => (A+B') (a,y))
      (integrable_averaging_rectangle (hA.add hB'))
    change (∫ a, (∫ y, (A+B') (a,y) ∂averagingMeasure d) ∂scaleMeasure) =
      (∫ y, (∫ a, (A+B') (a,y) ∂scaleMeasure) ∂averagingMeasure d) at hh
    simp_rw [hsplit, hFTC, integral_neg, integral_mul_const, hiφ, one_mul] at hh
    exact (neg_injective hh).symm
  rw [spaceFDeriv_apply hu, hid]
  have hpoint (a : ℝ) (y : Space d) (hy : y ∈ Metric.closedBall (0 : Space d) 1) :
      ‖(D'-B') (a,y)‖ ≤ F (a,y) * ‖e‖ := by
    have hDy : ‖D' (a,y)‖ ≤ (K * ‖T (Z (a,y))‖) * ‖e‖ := by
      have he := (fderiv ℝ φ y).le_opNorm e
      have hb : ‖fderiv ℝ φ y‖ ≤ |D| := (hD y).trans (le_abs_self D)
      dsimp [D']
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      calc
        2 * ‖fderiv ℝ φ y e‖ * ‖T (Z (a,y))‖ ≤
            2 * (|D| * ‖e‖) * ‖T (Z (a,y))‖ := by gcongr; exact he.trans (by gcongr)
        _ = (2*|D| * ‖T (Z (a,y))‖) * ‖e‖ := by ring
        _ ≤ _ := by dsimp [K]; gcongr; linarith
    have hBy : ‖B' (a,y)‖ ≤ (L * ‖spatialHessian u (Z (a,y)).1 (Z (a,y)).2‖) * ‖e‖ := by
      have hy' : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
      have hb : ‖φ y‖ ≤ |B| := (hB y).trans (le_abs_self B)
      dsimp [B']
      rw [abs_mul]
      calc
        _ ≤ |B| * (H * ‖spatialHessian u (t+a^2) (x+a • y)‖ * 1 * ‖e‖) := by
          apply mul_le_mul hb _ (abs_nonneg _) (abs_nonneg _)
          exact (spaceSecond_bound hu hH (t+a^2) (x+a • y) y e).trans
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hy' (by positivity)) (norm_nonneg e))
        _ = (|B| * H * ‖spatialHessian u (t+a^2) (x+a • y)‖) * ‖e‖ := by ring
        _ ≤ _ := by dsimp [L, Z]; gcongr; linarith
    exact (norm_sub_le _ _).trans (by dsimp [F]; rw [add_mul]; exact add_le_add hDy hBy)
  calc
    _ ≤ ∫ a, ‖∫ y, (D'-B') (a,y) ∂averagingMeasure d‖ ∂scaleMeasure :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ a, (∫ y, F (a,y) * ‖e‖ ∂averagingMeasure d) ∂scaleMeasure := by
      have hi := integrable_averaging_rectangle (hD'.sub hB')
      apply integral_mono_ae hi.integral_prod_left.norm (hFi.mul_const ‖e‖).integral_prod_left
      filter_upwards [hi.prod_right_ae, (hFi.mul_const ‖e‖).prod_right_ae] with a ha ha'
      apply (norm_integral_le_integral_norm _).trans
      apply integral_mono_ae ha.norm ha'
      filter_upwards [ae_restrict_mem (μ := (volume : Measure (Space d))) Metric.isClosed_closedBall.measurableSet]
        with y hy using hpoint a y hy
    _ = _ := by simp_rw [integral_mul_const]

private noncomputable def powerNorm {X : Type*} [MeasurableSpace X]
    (p : ℝ) (μ : Measure X) (F : X → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ x, F x ^ p ∂μ) ^ (1/p)

private theorem powerNorm_mono {X : Type*} [MeasurableSpace X]
    {p : ℝ} (hp : 0 < p) {μ : Measure X} {F G : X → ℝ≥0∞} (h : ∀ x, F x ≤ G x) :
    powerNorm p μ F ≤ powerNorm p μ G :=
  ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow (h x) hp.le) (by positivity)

private theorem powerNorm_rpow {X : Type*} [MeasurableSpace X]
    {p : ℝ} (hp : 0 < p) (μ : Measure X) (F : X → ℝ≥0∞) :
    (powerNorm p μ F) ^ p = ∫⁻ x, F x ^ p ∂μ := by
  rw [powerNorm, ← ENNReal.rpow_mul, show (1/p)*p = 1 by field_simp, ENNReal.rpow_one]

private theorem powerNorm_eq_eLpNorm {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {p : ℝ} (hp : 0 < p) (μ : Measure X) (F : X → E) :
    powerNorm p μ (fun x => ‖F x‖ₑ) = eLpNorm F (ENNReal.ofReal p) μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp)
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le, powerNorm]

private theorem powerNorm_le_integral {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (μ : Measure X) (ν : Measure A) [SFinite μ] [SFinite ν] {r : ℝ} (hr : 1 < r)
    {G : X → ℝ≥0∞} {F : A → X → ℝ≥0∞} (hG : Measurable G)
    (hF : Measurable (Function.uncurry F)) (hGtop : powerNorm r μ G ≠ ⊤)
    (h : ∀ x, G x ≤ ∫⁻ a, F a x ∂ν) :
    powerNorm r μ G ≤ ∫⁻ a, powerNorm r μ (F a) ∂ν := by
  let J := powerNorm r μ G
  by_cases hJ : J = 0
  · change J ≤ _
    rw [hJ]
    exact bot_le
  let r' := (1-r⁻¹)⁻¹
  have hconj : r.HolderConjugate r' := by
    rw [Real.holderConjugate_iff]
    simp [r', hr]
  have hm : Measurable (fun a => powerNorm r μ (F a)) :=
    ((hF.pow_const r).lintegral_prod_right').pow_const _
  have hprod : Measurable (fun z : X × A => F z.2 z.1 * G z.1 ^ (r-1)) :=
    (hF.comp measurable_swap).mul ((hG.comp measurable_fst).pow_const _)
  have hpow : J ^ r = (J ^ (r-1)) * J := by
    calc
      J ^ r = J ^ ((r-1)+1) := by congr 1 <;> ring
      _ = _ := by rw [ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, ENNReal.rpow_one]
  have hconjexp : r * (1/r') = r - 1 := by
    simp only [r', one_div, inv_inv]
    field_simp
  have hI : J ^ r ≤ (∫⁻ a, powerNorm r μ (F a) ∂ν) * J ^ (r-1) := calc
    _ = ∫⁻ x, G x * G x ^ (r-1) ∂μ := by
      rw [powerNorm_rpow (by linarith : 0 < r)]
      apply lintegral_congr
      intro x
      nth_rw 2 [← ENNReal.rpow_one (G x)]
      rw [← ENNReal.rpow_add_of_nonneg 1 (r-1) zero_le_one (by linarith)]
      ring_nf
    _ ≤ ∫⁻ x, (∫⁻ a, F a x ∂ν) * G x ^ (r-1) ∂μ :=
      lintegral_mono fun x => mul_le_mul_of_nonneg_right (h x) bot_le
    _ = ∫⁻ a, (∫⁻ x, F a x * G x ^ (r-1) ∂μ) ∂ν := by
      calc
        _ = ∫⁻ x, (∫⁻ a, F a x * G x ^ (r-1) ∂ν) ∂μ := by
          apply lintegral_congr
          intro x
          exact (lintegral_mul_const _ (hF.comp (measurable_id.prodMk measurable_const))).symm
        _ = _ := lintegral_lintegral_swap hprod.aemeasurable
    _ ≤ ∫⁻ a, powerNorm r μ (F a) * J ^ (r-1) ∂ν := by
      apply lintegral_mono
      intro a
      have ha : Measurable (F a) := hF.comp (measurable_const.prodMk measurable_id)
      have hh := ENNReal.lintegral_mul_rpow_le_lintegral_rpow_mul_lintegral_rpow
        (μ := μ) hconj ha.aemeasurable hG.aemeasurable
      rwa [← powerNorm_rpow (by linarith : 0 < r) μ G, ← ENNReal.rpow_mul, hconjexp] at hh
    _ = _ := lintegral_mul_const _ hm
  rw [hpow, mul_comm (J ^ (r-1)) J] at hI
  exact (ENNReal.mul_le_mul_iff_left (ENNReal.rpow_pos (bot_lt_iff_ne_bot.mpr hJ) hGtop).ne'
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) hGtop)).mp hI

private theorem powerNorm_interpolate {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p r : ℝ} (hp : 0 < p) (hpr : p ≤ r) {F : X → ℝ≥0∞} (hF : Measurable F)
    {P S : ℝ≥0∞} (hP : powerNorm p μ F ≤ P) (hS : ∀ x, F x ≤ S) :
    powerNorm r μ F ≤ S ^ ((r-p)/r) * P ^ (p/r) := by
  have hr : 0 < r := hp.trans_le hpr
  have hdiff : 0 ≤ r-p := sub_nonneg.mpr hpr
  have hI : (∫⁻ x, F x ^ r ∂μ) ≤ S ^ (r-p) * P ^ p := calc
    _ = ∫⁻ x, F x ^ (r-p) * F x ^ p ∂μ := by
      apply lintegral_congr
      intro x
      rw [← ENNReal.rpow_add_of_nonneg _ _ hdiff hp.le, sub_add_cancel]
    _ ≤ ∫⁻ x, S ^ (r-p) * F x ^ p ∂μ :=
      lintegral_mono fun x => mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow (hS x) hdiff) bot_le
    _ = S ^ (r-p) * (powerNorm p μ F) ^ p := by
      rw [lintegral_const_mul _ (hF.pow_const _), powerNorm_rpow hp]
    _ ≤ _ := mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hP hp.le) bot_le
  unfold powerNorm
  apply (ENNReal.rpow_le_rpow hI (by positivity : 0 ≤ 1/r)).trans_eq
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  simp only [div_eq_mul_inv, one_mul]

private theorem space_lintegral_affine {d : ℕ} {a : ℝ} (ha : 0 < a) (x : Space d)
    {F : Space d → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y, F (x + a • y)) = (ENNReal.ofReal a) ^ (-(d : ℝ)) * ∫⁻ y, F y := by
  let μ : Measure (Space d) := volume
  have hsmul : Measurable (fun y : Space d => a • y) := measurable_const_smul a
  change (∫⁻ y, (F ∘ (fun z : Space d => x+z)) (a • y) ∂μ) = _
  rw [← lintegral_map (μ := μ) (f := F ∘ (fun z : Space d => x+z))
    (hF.comp (measurable_const.add measurable_id)) hsmul,
    Measure.map_addHaar_smul μ ha.ne', finrank_euclideanSpace_fin, lintegral_smul_measure]
  change ENNReal.ofReal |(a^d)⁻¹| * (∫⁻ y, F (x+y) ∂μ) = _
  rw [(measurePreserving_add_left μ x).lintegral_comp hF]
  rw [abs_of_pos (inv_pos.mpr (pow_pos ha d)), ENNReal.rpow_neg, ENNReal.rpow_natCast,
    ENNReal.ofReal_inv_of_pos (pow_pos ha d), ENNReal.ofReal_pow ha.le]

private theorem space_average_powerNorm (d : ℕ) (p r : ℝ) (hp : 1 < p) (hpr : p ≤ r) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C < ⊤ ∧
      ∀ (a : ℝ), 0 < a → ∀ F : Space d → ℝ≥0∞, Measurable F →
        powerNorm r volume (fun x => ∫⁻ y in Metric.closedBall (0 : Space d) 1, F (x+a • y)) ≤
          C * ENNReal.ofReal a ^ (-(d : ℝ)*(1/p-1/r)) * powerNorm p volume F := by
  let V := volume (Metric.closedBall (0 : Space d) 1)
  let μ : Measure (Space d) := volume.restrict (Metric.closedBall 0 1)
  let p' := (1-p⁻¹)⁻¹
  let D := V ^ (1/p')
  let P := D * V ^ (1/p)
  have hp₀ : 0 < p := by linarith
  have hr : 0 < r := hp₀.trans_le hpr
  have hp' : p.HolderConjugate p' := by rw [Real.holderConjugate_iff]; simp [p', hp]
  have hdiff : 0 ≤ (r-p)/r := div_nonneg (sub_nonneg.mpr hpr) hr.le
  have hpr₀ : 0 ≤ p/r := by positivity
  have hV : V ≠ ⊤ := (isCompact_closedBall (0 : Space d) 1).measure_ne_top
  have hD : D ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by
    have := hp'.symm.pos
    positivity) hV
  have hP : P ≠ ⊤ := ENNReal.mul_ne_top hD (ENNReal.rpow_ne_top_of_nonneg (by positivity) hV)
  let C := D ^ ((r-p)/r) * P ^ (p/r)
  have hCtop : C + 1 < ⊤ := ENNReal.add_lt_top.mpr ⟨
    lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hdiff hD)
      (ENNReal.rpow_ne_top_of_nonneg hpr₀ hP)), ENNReal.one_lt_top⟩
  refine ⟨C+1, by positivity, hCtop, ?_⟩
  intro a ha F hF
  let A : Space d → ℝ≥0∞ := fun x => ∫⁻ y, F (x+a • y) ∂μ
  let N := powerNorm p volume F
  let W := (ENNReal.ofReal a) ^ (-(d : ℝ)/p)
  let Q : Space d → ℝ≥0∞ := fun x => ∫⁻ y, F (x+a • y) ^ p ∂μ
  have hm : Measurable (fun z : Space d × Space d => F (z.1+a • z.2)) :=
    hF.comp (measurable_fst.add ((measurable_const_smul a).comp measurable_snd))
  have hA : Measurable A := hm.lintegral_prod_right'
  have hQ : Measurable Q := (hm.pow_const p).lintegral_prod_right'
  have hpoint (x : Space d) : A x ≤ D * (Q x) ^ (1/p) := by
    have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hp'.symm
      (f := fun _ => 1) (g := fun y => F (x+a • y)) measurable_const.aemeasurable
      (hF.comp (measurable_const.add (measurable_const_smul a))).aemeasurable
    simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const] at hh
    rw [show μ Set.univ = V by simp [μ, V]] at hh
    exact hh
  have hS (x : Space d) : A x ≤ (D * W) * N := calc
    _ ≤ D * (Q x) ^ (1/p) := hpoint x
    _ ≤ D * ((ENNReal.ofReal a) ^ (-(d : ℝ)) * (∫⁻ y, F y ^ p)) ^ (1/p) := by
      gcongr
      exact (setLIntegral_le_lintegral _ _).trans_eq (space_lintegral_affine ha x (hF.pow_const p))
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, mul_assoc]
      rw [show -(d : ℝ) * (1/p) = -(d : ℝ)/p by ring]
      rfl
  have hIntQ : (∫⁻ x, Q x) = V * ∫⁻ x, F x ^ p := by
    unfold Q
    rw [lintegral_lintegral_swap (hm.pow_const p).aemeasurable]
    simp_rw [show ∀ y : Space d, (∫⁻ x, F (x + a • y) ^ p) = ∫⁻ x, F x ^ p from fun y => by
      simp_rw [add_comm _ (a • y)]
      exact (measurePreserving_add_left (volume : Measure (Space d)) (a • y)).lintegral_comp
        (hF.pow_const p)]
    rw [lintegral_const, mul_comm]
    simp only [μ, V, Measure.restrict_apply_univ]
  have hAp : powerNorm p volume A ≤ P * N := by
    have hi : (∫⁻ x, A x ^ p) ≤ D ^ p * (V * ∫⁻ x, F x ^ p) := calc
      _ ≤ ∫⁻ x, D ^ p * Q x := by
        apply lintegral_mono
        intro x
        have h := ENNReal.rpow_le_rpow (hpoint x) hp₀.le
        rwa [ENNReal.mul_rpow_of_nonneg _ _ hp₀.le, ← ENNReal.rpow_mul (Q x) (1/p) p,
          show (1/p)*p = 1 by field_simp, ENNReal.rpow_one] at h
      _ = _ := by rw [lintegral_const_mul _ hQ, hIntQ]
    unfold powerNorm
    apply (ENNReal.rpow_le_rpow hi (by positivity : 0 ≤ 1/p)).trans_eq
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, show p*(1/p) = 1 by field_simp, ENNReal.rpow_one]
    exact (mul_assoc _ _ _).symm
  have he : (-(d : ℝ)/p) * ((r-p)/r) = -(d : ℝ)*(1/p-1/r) := by field_simp
  have he' : (r-p)/r + p/r = 1 := by rw [← add_div]; field_simp <;> ring
  change powerNorm r volume A ≤ _
  calc
    _ ≤ ((D * W) * N) ^ ((r-p)/r) * (P*N) ^ (p/r) :=
      powerNorm_interpolate volume hp₀ hpr hA hAp hS
    _ = C * (ENNReal.ofReal a) ^ (-(d : ℝ)*(1/p-1/r)) * N := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hdiff, ENNReal.mul_rpow_of_nonneg _ _ hdiff,
        ENNReal.mul_rpow_of_nonneg _ _ hpr₀, show W ^ ((r-p)/r) =
          ENNReal.ofReal a ^ (-(d : ℝ)*(1/p-1/r)) by rw [← ENNReal.rpow_mul, he]]
      calc
        _ = C * (ENNReal.ofReal a) ^ (-(d : ℝ)*(1/p-1/r)) *
            (N ^ ((r-p)/r) * N ^ (p/r)) := by unfold C; ac_rfl
        _ = _ := by rw [← ENNReal.rpow_add_of_nonneg _ _ hdiff hpr₀, he', ENNReal.rpow_one]
    _ ≤ _ := by gcongr; exact le_self_add

private theorem powerNorm_const_mul {X : Type*} [MeasurableSpace X]
    {p : ℝ} (hp : 0 < p) (μ : Measure X) {F : X → ℝ≥0∞} (hF : Measurable F) (C : ℝ≥0∞) :
    powerNorm p μ (fun x => C * F x) = C * powerNorm p μ F := by
  unfold powerNorm
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  have hm : Measurable (fun x => F x ^ p) := hF.pow_const p
  rw [lintegral_const_mul _ hm, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul C,
    show p*(1/p) = 1 by field_simp, ENNReal.rpow_one]

private theorem measurable_powerNorm_section {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    {μ : Measure X} [SFinite μ] (p : ℝ) {F : A × X → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun a => powerNorm p μ (fun x => F (a,x))) :=
  ((hF.pow_const p).lintegral_prod_right').pow_const _

private theorem powerNorm_mono_measure {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    (hμ : μ ≤ ν) {p : ℝ} (hp : 0 < p) (F : X → ℝ≥0∞) :
    powerNorm p μ F ≤ powerNorm p ν F :=
  ENNReal.rpow_le_rpow (lintegral_mono' hμ le_rfl) (by positivity)

private theorem time_scale_le_potential (α : ℝ) (F : ℝ → ℝ≥0∞) (t : ℝ) :
    (∫⁻ a in Ioo (0 : ℝ) 1, ENNReal.ofReal a ^ (2*α-1) * F (t+a^2)) ≤
      timePotential α F t := by
  have hd (a : ℝ) : HasDerivWithinAt (fun b : ℝ => b^2) (2*a) (Ioo (0:ℝ) 1) a := by
    simpa using (hasDerivAt_pow 2 a).hasDerivWithinAt
  have hinj : InjOn (fun a : ℝ => a^2) (Ioo (0:ℝ) 1) := by
    intro a ha b hb he
    have hzero : (a-b)*(a+b) = 0 := by nlinarith only [he]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right (add_pos ha.1 hb.1).ne')
  let k : ℝ → ℝ≥0∞ := fun h => ENNReal.ofReal h ^ (α-1) * F (t+h)
  calc
    _ ≤ ∫⁻ a in Ioo (0:ℝ) 1, ENNReal.ofReal (2*a) * k (a^2) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo :
        MeasurableSet (Ioo (0 : ℝ) 1))] with a ha
      have ha₀ : ENNReal.ofReal a ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr ha.1
      dsimp [k]
      have hker : ENNReal.ofReal a ^ (2*α-1) =
          ENNReal.ofReal a * (ENNReal.ofReal (a^2)) ^ (α-1) := by
        rw [show 2*α-1 = 1+2*(α-1) by ring,
          ENNReal.rpow_add _ _ ha₀ ENNReal.ofReal_ne_top, ENNReal.rpow_one, ENNReal.rpow_mul,
          ENNReal.rpow_two, ENNReal.ofReal_pow ha.1.le]
      rw [hker, ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ)), mul_assoc (ENNReal.ofReal 2)]
      have htwo : 1 ≤ ENNReal.ofReal 2 := by norm_num [ENNReal.one_le_ofReal]
      rw [mul_assoc (ENNReal.ofReal a)]
      exact le_mul_of_one_le_left bot_le htwo
    _ = ∫⁻ h in (fun a : ℝ => a^2) '' Ioo (0:ℝ) 1, k h := by
      rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo (fun a _ => hd a) hinj]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo :
        MeasurableSet (Ioo (0 : ℝ) 1))] with a ha
      rw [abs_of_pos (mul_pos two_pos ha.1)]
    _ ≤ _ := lintegral_mono_set (by rintro _ ⟨a, ha, rfl⟩; exact sq_pos_of_pos ha.1)

private theorem powerNorm_parabolic (d : ℕ) (p q r s : ℝ)
    (hp : 1 < p) (hq : 1 < q) (hpr : p ≤ r) (hqs : q < s)
    (hscale : (d : ℝ)/p + 2/q = 1+(d : ℝ)/r+2/s) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C < ⊤ ∧
      ∀ (G F : ℝ × Space d → ℝ≥0∞), Measurable G → Measurable F →
        (∀ t, powerNorm r (volume.restrict (Metric.ball 0 1)) (fun x => G (t,x)) ≠ ⊤) →
        (∃ B < ⊤, ∀ t, powerNorm p volume (fun x => F (t,x)) ≤ B) →
        (∫⁻ t, (powerNorm p volume (fun x => F (t,x))) ^ q) < ⊤ →
        (∀ t ∈ Ioo (0 : ℝ) 1, ∀ x, G (t,x) ≤
          ∫⁻ a in Ioo (0:ℝ) 1, ∫⁻ y in Metric.closedBall (0 : Space d) 1, F (t+a^2,x+a • y)) →
        powerNorm s (volume.restrict (Ioo (0 : ℝ) 1))
          (fun t => powerNorm r (volume.restrict (Metric.ball 0 1)) (fun x => G (t,x))) ≤
            C * powerNorm q volume (fun t => powerNorm p volume (fun x => F (t,x))) := by
  obtain ⟨A, hA, hAtop, hsp⟩ := space_average_powerNorm d p r hp hpr
  obtain ⟨B, hB, hBtop, ht⟩ := timePotential_lintegral_rpow q s hq hqs
  refine ⟨A*B, pos_iff_ne_zero.mpr (mul_ne_zero hA.ne' hB.ne'), ENNReal.mul_lt_top hAtop hBtop, ?_⟩
  intro G F hG hF hGt hFt hFint hpt
  let α := 1/q-1/s
  let μ : Measure (Space d) := volume.restrict (Metric.ball 0 1)
  let ν : Measure ℝ := volume.restrict (Ioo 0 1)
  let f : ℝ → ℝ≥0∞ := fun t => powerNorm p volume (fun x => F (t,x))
  have hf : Measurable f := measurable_powerNorm_section p hF
  have hs₀ : 0 < s := by linarith
  have hr : 1 < r := hp.trans_le hpr
  have he : -(d : ℝ)*(1/p-1/r) = 2*α-1 := by
    dsimp [α]
    rw [show -(d : ℝ)*(1/p-1/r) = -((d : ℝ)/p)+(d : ℝ)/r by ring,
      show 2*(1/q-1/s) = 2/q-2/s by ring]
    linarith only [hscale]
  have hpt' (t : ℝ) (hmem : t ∈ Ioo (0:ℝ) 1) :
      powerNorm r μ (fun x => G (t,x)) ≤ A * timePotential α f t := by
    let H : ℝ → Space d → ℝ≥0∞ := fun a x =>
      ∫⁻ y in Metric.closedBall (0 : Space d) 1, F (t+a^2,x+a • y)
    have hH : Measurable (Function.uncurry H) := by
      have hm : Measurable (fun z : (ℝ × Space d) × Space d =>
          F (t+z.1.1^2,z.1.2+z.1.1 • z.2)) := hF.comp (by fun_prop)
      exact hm.lintegral_prod_right'
    have hi := powerNorm_le_integral μ ν hr (hG.comp (measurable_const.prodMk measurable_id))
      hH (hGt t) (hpt t hmem)
    refine hi.trans ?_
    calc
      _ ≤ ∫⁻ a, A * (ENNReal.ofReal a ^ (2*α-1) * f (t+a^2)) ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo :
          MeasurableSet (Ioo (0 : ℝ) 1))] with a ha
        have hh := hsp a ha.1 (fun x => F (t+a^2,x))
          (hF.comp (measurable_const.prodMk measurable_id))
        rw [he, mul_assoc] at hh
        exact (powerNorm_mono_measure Measure.restrict_le_self (by linarith : 0 < r) (H a)).trans hh
      _ ≤ _ := by
        have hm : Measurable (fun a : ℝ => ENNReal.ofReal a ^ (2*α-1) * f (t+a^2)) :=
          (measurable_id.ennreal_ofReal.pow_const _).mul (hf.comp (by fun_prop))
        rw [lintegral_const_mul _ hm]
        exact mul_le_mul_of_nonneg_left (time_scale_le_potential α f t) bot_le
  have hpot := measurable_timePotential α hf
  calc
    _ ≤ powerNorm s ν (fun t => A * timePotential α f t) := by
      apply ENNReal.rpow_le_rpow _ (by positivity : 0 ≤ 1/s)
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo :
        MeasurableSet (Ioo (0 : ℝ) 1))] with t hmem
      exact ENNReal.rpow_le_rpow (hpt' t hmem) hs₀.le
    _ ≤ powerNorm s volume (fun t => A * timePotential α f t) :=
      powerNorm_mono_measure Measure.restrict_le_self hs₀ _
    _ ≤ _ := by
      rw [powerNorm_const_mul hs₀ volume hpot, mul_assoc]
      exact mul_le_mul_of_nonneg_left (ht f hf hFt hFint) bot_le

private noncomputable abbrev spaceMeasure (d : ℕ) : Measure (Space d) :=
  volume.restrict (Metric.ball 0 1)

private noncomputable def sectionPower {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (p : ℝ) (μ : Measure (Space d)) (F : ℝ × Space d → E) (t : ℝ) : ℝ≥0∞ :=
  powerNorm p μ (fun x => ‖F (t,x)‖ₑ)

private theorem sectionPower_bound {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {F : ℝ × Space d → E} (hK : ∃ K : ℝ, ∀ z, ‖F z‖ ≤ K)
    {p : ℝ} (hp : 0 < p) (μ : Measure (Space d)) [IsFiniteMeasure μ] :
    ∃ B < ⊤, ∀ t, sectionPower p μ F t ≤ B := by
  obtain ⟨K, hK⟩ := hK
  refine ⟨(ENNReal.ofReal K ^ p * μ univ) ^ (1/p), ?_, ?_⟩
  · exact lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top)
        (measure_ne_top _ _)))
  · intro t
    have h := powerNorm_mono hp (μ := μ) (F := fun x => ‖F (t,x)‖ₑ)
      (G := fun _ => ENNReal.ofReal K) (fun x => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hK (t,x)))
    simpa only [sectionPower, powerNorm, lintegral_const] using h

private theorem sectionPower_restrict {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {F : ℝ × Space d → E} (h0 : ∀ z, z ∉ cylinder d → F z = 0)
    {p : ℝ} (hp : 0 < p) (t : ℝ) :
    sectionPower p volume F t = sectionPower p (spaceMeasure d) F t := by
  unfold sectionPower
  rw [powerNorm_eq_eLpNorm hp, powerNorm_eq_eLpNorm hp]
  symm
  apply eLpNorm_restrict_eq_of_support_subset
  intro x hx
  by_contra h
  exact (Function.mem_support.mp hx) (h0 (t,x) (fun hz => h hz.2))

private theorem sectionPower_time_restrict {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {F : ℝ × Space d → E} (h0 : ∀ z, z ∉ cylinder d → F z = 0)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (∫⁻ t, sectionPower p volume F t ^ q) =
      ∫⁻ t, sectionPower p (spaceMeasure d) F t ^ q ∂scaleMeasure := by
  simp_rw [sectionPower_restrict h0 hp]
  symm
  apply setLIntegral_eq_of_support_subset
  intro t ht
  by_contra h
  have hz : ∀ x, F (t,x) = 0 := fun x => h0 (t,x) (fun hz => h hz.1)
  exact (Function.mem_support.mp ht) (by simp [sectionPower, powerNorm, hz, hp, hq])

private theorem mixedNorm_eq_powerNorm {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {F : ℝ × Space d → E} (hF : Continuous F) (hK : ∃ K : ℝ, ∀ z, ‖F z‖ ≤ K)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    mixedNorm p q (fun t x => F (t,x)) =
      (powerNorm q scaleMeasure (sectionPower p (spaceMeasure d) F)).toReal := by
  have : IsFiniteMeasure (spaceMeasure d) := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  obtain ⟨B, hB, hBt⟩ := sectionPower_bound hK hp (spaceMeasure d)
  have he (t : ℝ) : sectionPower p (spaceMeasure d) F t =
      ‖lpNorm (fun x => F (t,x)) (ENNReal.ofReal p) (spaceMeasure d)‖ₑ := by
    have ht : Continuous (fun x => F (t,x)) := hF.comp (continuous_const.prodMk continuous_id)
    have htop : sectionPower p (spaceMeasure d) F t ≠ ⊤ := ne_top_of_le_ne_top hB.ne (hBt t)
    rw [Real.enorm_eq_ofReal lpNorm_nonneg, ← toReal_eLpNorm ht.aestronglyMeasurable,
      ← powerNorm_eq_eLpNorm hp]
    exact (ENNReal.ofReal_toReal htop).symm
  have hm := measurable_section_lpNorm hF hp (spaceMeasure d)
  unfold mixedNorm
  rw [← toReal_eLpNorm hm.aestronglyMeasurable, ← powerNorm_eq_eLpNorm hq]
  exact congrArg (fun f => (powerNorm q scaleMeasure f).toReal) (funext fun t => (he t).symm)

private theorem powerNorm_add_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F G : X → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) {p : ℝ} (hp : 1 ≤ p) :
    powerNorm p μ (fun x => F x + G x) ≤ powerNorm p μ F + powerNorm p μ G :=
  ENNReal.lintegral_Lp_add_le hF.aemeasurable hG.aemeasurable hp

private theorem powerNorm_finite {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {F : X → ℝ≥0∞} {B : ℝ≥0∞} (hB : B < ⊤) (h : ∀ x, F x ≤ B)
    {p : ℝ} (hp : 0 < p) : powerNorm p μ F < ⊤ := by
  apply (powerNorm_mono hp h).trans_lt
  simp only [powerNorm, lintegral_const]
  exact lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le hB.ne) (measure_ne_top _ _)))

private theorem compactSupport_gradient {d : ℕ} {u : ℝ × Space d → ℝ}
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    HasCompactSupport (fun z : ℝ × Space d => gradient (fun y => u (z.1,y)) z.2) := by
  let L := (InnerProductSpace.toDual ℝ (Space d)).symm
  let E := continuousMultilinearCurryFin1 ℝ (Space d) ℝ
  have he (v : Space d → ℝ) (x : Space d) : E (iteratedFDeriv ℝ 1 v x) = fderiv ℝ v x := by
    ext1 w
    simp [E, iteratedFDeriv_one_apply]
  have hRep : (fun z : ℝ × Space d => gradient (fun y => u (z.1,y)) z.2) =
      (fun M => L (E (restrictSpaceJet d 1 M))) ∘ iteratedFDeriv ℝ 1 u := by
    funext z
    rcases z with ⟨t,x⟩
    change L (fderiv ℝ (fun y => u (t,y)) x) = _
    rw [← he, spaceJet_eq hu]
    rfl
  rw [hRep]
  exact (hc.iteratedFDeriv 1).comp_left (by simp)

set_option maxHeartbeats 2200000 in
private theorem increasing_time_exponent (d : ℕ) (p q r s : ℝ)
    (hp : 1 < p) (hq : 1 < q) (hpr : p ≤ r) (hqs : q < s)
    (hscale : (d : ℝ)/p + 2/q = 1+(d : ℝ)/r+2/s) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ × Space d → ℝ,
      ContDiff ℝ ∞ u → HasCompactSupport u → tsupport u ⊆ cylinder d →
        mixedNorm r s (fun t x => gradient (fun y => u (t,y)) x) ≤
          C * (mixedNorm p q (fun t x => deriv (fun τ => u (τ,x)) t) +
            mixedNorm p q (spatialHessian u)) := by
  obtain ⟨K, L, hK, hL, havg⟩ := @parabolic_averaging d
  obtain ⟨C, hC, hCt, hpar⟩ := powerNorm_parabolic d p q r s hp hq hpr hqs hscale
  refine ⟨C.toReal * (K+L), mul_pos (ENNReal.toReal_pos hC.ne' hCt.ne) (add_pos hK hL), ?_⟩
  intro u hu hc hs
  let G : ℝ × Space d → Space d := fun z => gradient (fun y => u (z.1,y)) z.2
  let T : ℝ × Space d → ℝ := fun z => deriv (fun τ => u (τ,z.2)) z.1
  let H : ℝ × Space d → EuclideanSpace ℝ (Fin d × Fin d) :=
    fun z => spatialHessian u z.1 z.2
  let F : ℝ × Space d → ℝ := fun z => K * ‖T z‖ + L * ‖H z‖
  let μ := spaceMeasure d
  let ν := scaleMeasure
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hp₀ : 0 < p := by linarith
  have hq₀ : 0 < q := by linarith
  have hr₀ : 0 < r := hp₀.trans_le hpr
  have hs₀ : 0 < s := hq₀.trans hqs
  have hGc : Continuous G := continuous_spatialGradient hu
  have hTc : Continuous T := (contDiff_timeDeriv hu).continuous
  have hHc : Continuous H := continuous_spatialHessian hu
  have hFc : Continuous F := (continuous_const.mul hTc.norm).add (continuous_const.mul hHc.norm)
  have hF₀ (z : ℝ × Space d) : 0 ≤ F z :=
    add_nonneg (mul_nonneg hK.le (norm_nonneg _)) (mul_nonneg hL.le (norm_nonneg _))
  have hFz (z : ℝ × Space d) (hz : z ∉ cylinder d) : F z = 0 := by
    rcases z with ⟨t,x⟩
    simp [F, T, H, timeDeriv_eq_zero_off_cylinder hu hs hz,
      spatialHessian_eq_zero_off_cylinder hu hs hz]
  have hGb := hGc.bounded_above_of_compact_support (compactSupport_gradient hu hc)
  have hTb := hTc.bounded_above_of_compact_support (compactSupport_timeDeriv hu hc)
  have hHb := hHc.bounded_above_of_compact_support (compactSupport_spatialHessian hu hc)
  have hFb : ∃ B : ℝ, ∀ z, ‖F z‖ ≤ B := by
    obtain ⟨KT, hKT⟩ := hTb
    obtain ⟨KH, hKH⟩ := hHb
    refine ⟨K*KT + L*KH, fun z => ?_⟩
    rw [Real.norm_of_nonneg (hF₀ z)]
    exact add_le_add (mul_le_mul_of_nonneg_left (hKT z) hK.le)
      (mul_le_mul_of_nonneg_left (hKH z) hL.le)
  obtain ⟨BG, hBG, hBGt⟩ := sectionPower_bound hGb hr₀ μ
  obtain ⟨BF, hBF, hBFt⟩ := sectionPower_bound hFb hp₀ μ
  have hFfin := powerNorm_finite ν hBF hBFt hq₀
  have hFt : ∃ B < ⊤, ∀ t, sectionPower p volume F t ≤ B :=
    ⟨BF, hBF, fun t => (sectionPower_restrict hFz hp₀ t).trans_le (hBFt t)⟩
  have hFint : (∫⁻ t, sectionPower p volume F t ^ q) < ⊤ := by
    rw [sectionPower_time_restrict hFz hp₀ hq₀, ← powerNorm_rpow hq₀ ν]
    exact lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg hq₀.le hFfin.ne)
  have hpt (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (x : Space d) :
      ‖G (t,x)‖ₑ ≤ ∫⁻ a, ∫⁻ y, ‖F (t+a^2,x+a • y)‖ₑ ∂averagingMeasure d ∂ν := by
    let P : ℝ × Space d → ℝ := fun z => F (t+z.1^2,x+z.1 • z.2)
    have hPc : Continuous P := hFc.comp (by fun_prop)
    have hPz : ∀ z, 0 ≤ P z := fun z => hF₀ _
    have hI := integrable_averaging_rectangle hPc
    have hest := ENNReal.ofReal_le_ofReal (havg u hu hs t ht x)
    rw [ofReal_norm] at hest
    refine hest.trans_eq ?_
    change ENNReal.ofReal (∫ a, (∫ y, P (a,y) ∂averagingMeasure d) ∂ν) = _
    rw [ofReal_integral_eq_lintegral_ofReal hI.integral_prod_left
      (Eventually.of_forall fun a => integral_nonneg fun y => hPz (a,y))]
    apply lintegral_congr_ae
    filter_upwards [hI.prod_right_ae] with a ha
    rw [ofReal_integral_eq_lintegral_ofReal ha (Eventually.of_forall fun y => hPz (a,y))]
    apply lintegral_congr
    intro y
    exact (Real.enorm_eq_ofReal (hPz (a,y))).symm
  have hE := hpar (fun z => ‖G z‖ₑ) (fun z => ‖F z‖ₑ)
    hGc.enorm.measurable hFc.enorm.measurable
    (fun t => ne_top_of_le_ne_top hBG.ne (hBGt t)) hFt hFint hpt
  change powerNorm s ν (sectionPower r μ G) ≤ C * powerNorm q volume (sectionPower p volume F) at hE
  have hEq : powerNorm q volume (sectionPower p volume F) = powerNorm q ν (sectionPower p μ F) := by
    unfold powerNorm
    rw [sectionPower_time_restrict hFz hp₀ hq₀]
  rw [hEq] at hE
  have hM := ENNReal.toReal_mono (ENNReal.mul_ne_top hCt.ne hFfin.ne) hE
  rw [ENNReal.toReal_mul, ← mixedNorm_eq_powerNorm hGc hGb hr₀ hs₀] at hM
  have hTF : Measurable (sectionPower p μ T) := measurable_powerNorm_section p hTc.enorm.measurable
  have hHF : Measurable (sectionPower p μ H) := measurable_powerNorm_section p hHc.enorm.measurable
  let W := ENNReal.ofReal (K+L)
  have hW : W < ⊤ := ENNReal.ofReal_lt_top
  have hsection (t : ℝ) : sectionPower p μ F t ≤ W * (sectionPower p μ T t + sectionPower p μ H t) := by
    have ht : Measurable (fun x : Space d => ‖T (t,x)‖ₑ) :=
      (hTc.comp (continuous_const.prodMk continuous_id)).enorm.measurable
    have hh : Measurable (fun x : Space d => ‖H (t,x)‖ₑ) :=
      (hHc.comp (continuous_const.prodMk continuous_id)).enorm.measurable
    have hm : Measurable (fun x : Space d => ‖T (t,x)‖ₑ + ‖H (t,x)‖ₑ) := ht.add hh
    calc
      _ ≤ powerNorm p μ (fun x => W * (‖T (t,x)‖ₑ + ‖H (t,x)‖ₑ)) := by
        apply powerNorm_mono hp₀
        intro x
        rw [Real.enorm_eq_ofReal (hF₀ (t,x)), ← ofReal_norm, ← ofReal_norm,
          ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
          ← ENNReal.ofReal_mul (add_nonneg hK.le hL.le)]
        apply ENNReal.ofReal_le_ofReal
        change K * ‖T (t,x)‖ + L * ‖H (t,x)‖ ≤ (K+L) * (‖T (t,x)‖ + ‖H (t,x)‖)
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL.le) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK.le) (norm_nonneg _))
      _ ≤ _ := by
        rw [powerNorm_const_mul hp₀ μ hm]
        exact mul_le_mul_of_nonneg_left (powerNorm_add_le ht hh hp.le) bot_le
  have hsum : powerNorm q ν (sectionPower p μ F) ≤
      W * (powerNorm q ν (sectionPower p μ T) + powerNorm q ν (sectionPower p μ H)) := by
    have hm : Measurable (fun t => sectionPower p μ T t + sectionPower p μ H t) := hTF.add hHF
    refine (powerNorm_mono hq₀ hsection).trans ?_
    rw [powerNorm_const_mul hq₀ ν hm]
    exact mul_le_mul_of_nonneg_left (powerNorm_add_le hTF hHF hq.le) bot_le
  obtain ⟨BT, hBT, hBTt⟩ := sectionPower_bound hTb hp₀ μ
  obtain ⟨BH, hBH, hBHt⟩ := sectionPower_bound hHb hp₀ μ
  have hR := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hW.ne (ENNReal.add_ne_top.mpr
      ⟨(powerNorm_finite ν hBT hBTt hq₀).ne, (powerNorm_finite ν hBH hBHt hq₀).ne⟩)) hsum
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (powerNorm_finite ν hBT hBTt hq₀).ne
    (powerNorm_finite ν hBH hBHt hq₀).ne, ENNReal.toReal_ofReal (add_nonneg hK.le hL.le),
    ← mixedNorm_eq_powerNorm hTc hTb hp₀ hq₀, ← mixedNorm_eq_powerNorm hHc hHb hp₀ hq₀] at hR
  exact hM.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hR ENNReal.toReal_nonneg)

end OMA.S_mo_379468

open OMA.S_mo_379468 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_379468.main := by
  intro d p q r s hp hq hpr hqs hdim hscale
  by_cases hd : d = 0
  · subst d
    refine ⟨1, zero_lt_one, ?_⟩
    intro u _ _ _
    have he : (fun t x => gradient (fun y => u (t, y)) x) = 0 := by
      funext t x
      exact Subsingleton.elim _ _
    rw [he]
    simpa [mixedNorm, lpNorm_zero] using
      add_nonneg (lpNorm_nonneg (f := fun t => lpNorm (fun x => deriv (fun τ => u (τ, x)) t)
        (ENNReal.ofReal p) (volume.restrict (Metric.ball 0 1))) (p := ENNReal.ofReal q)
        (μ := volume.restrict (Set.Ioo 0 1))) lpNorm_nonneg
  by_cases hqs' : q = s
  · subst s
    have he : (d : ℝ)/p = 1 + (d : ℝ)/r := by linarith
    obtain ⟨C, hC, h⟩ := same_time_exponent d (Nat.pos_of_ne_zero hd) p q r hp hpr he
    refine ⟨C, hC, fun u hu hc hs => (h u hu hc hs).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left lpNorm_nonneg) hC.le
  have hlt : q < s := lt_of_le_of_ne hqs hqs'
  exact increasing_time_exponent d p q r s hp hq hpr hlt hscale
