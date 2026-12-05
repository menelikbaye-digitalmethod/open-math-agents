import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R1

/-!
# Recover linear growth from a quadratic primitive

For a monotone function, the adjacent backward and forward integral averages bound
its value. The quadratic asymptotic at the dilations 1 − h and 1 + h gives errors
of size c h / 2 on either side.
-/

open Filter MeasureTheory
open scoped Topology

private theorem primitive_chord {F : ℝ → ℝ} (hF : Monotone F) {a b : ℝ} (hab : a ≤ b) :
    (b - a) * F a ≤ (∫ t in 0..b, F t) - (∫ t in 0..a, F t) ∧
    (∫ t in 0..b, F t) - (∫ t in 0..a, F t) ≤ (b - a) * F b := by
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (a := 0) (b := a) (μ := volume))
    (hF.intervalIntegrable (b := b))
  have hdiff : (∫ t in 0..b, F t) - (∫ t in 0..a, F t) = ∫ t in a..b, F t := by
    linarith
  rw [hdiff]
  constructor
  · simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on hab (intervalIntegrable_const : IntervalIntegrable
        (fun _ : ℝ => F a) volume a b) hF.intervalIntegrable (fun t ht => hF ht.1)
  · simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on hab hF.intervalIntegrable (intervalIntegrable_const :
        IntervalIntegrable (fun _ : ℝ => F b) volume a b) (fun t ht => hF ht.2)

theorem OMA.solution : OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R1.H1 := by
  intro F c hF hc hB
  let B := fun x : ℝ => ∫ t in 0..x, F t
  change Tendsto (fun x : ℝ => B x / x ^ 2) atTop (𝓝 (c / 2)) at hB
  have scaled (u : ℝ) (hu : 0 < u) :
      Tendsto (fun x : ℝ => B (u * x) / x ^ 2) atTop (𝓝 (c / 2 * u ^ 2)) := by
    have ht := (hB.comp (tendsto_id.const_mul_atTop hu)).mul_const (u ^ 2)
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    change B (u * x) / (u * x) ^ 2 * u ^ 2 = B (u * x) / x ^ 2
    field_simp
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let h := min (1 / 2 : ℝ) (ε / (c + 1))
  have hc1 : 0 < c + 1 := by linarith
  have hh : 0 < h := lt_min (by norm_num) (div_pos hε hc1)
  have hsmall : h ≤ (1 / 2 : ℝ) := min_le_left _ _
  have heps : c * h / 2 < ε := by
    have haux : h * (c + 1) ≤ ε := (le_div_iff₀ hc1).mp (min_le_right _ _)
    nlinarith [mul_nonneg hc hh.le]
  have upper : Tendsto (fun x : ℝ => (B ((1 + h) * x) / x ^ 2 - B x / x ^ 2) / h)
      atTop (𝓝 (c + c * h / 2)) := by
    have ht := ((scaled (1 + h) (by linarith)).sub hB).div_const h
    convert ht using 2
    field_simp
    ring
  have lower : Tendsto (fun x : ℝ => (B x / x ^ 2 - B ((1 - h) * x) / x ^ 2) / h)
      atTop (𝓝 (c - c * h / 2)) := by
    have ht := (hB.sub (scaled (1 - h) (by linarith))).div_const h
    convert ht using 2
    field_simp
    ring
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    lower.eventually_const_lt (show c - ε < c - c * h / 2 by linarith),
    upper.eventually_lt_const (show c + c * h / 2 < c + ε by linarith)] with x hx hl hu
  have hneg : (1 - h) * x ≤ x := by nlinarith [mul_nonneg hh.le hx.le]
  have hpos : x ≤ (1 + h) * x := by nlinarith [mul_nonneg hh.le hx.le]
  have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
  have ident : F x / x * h * x ^ 2 = h * x * F x := by field_simp
  have hlow : (B x / x ^ 2 - B ((1 - h) * x) / x ^ 2) / h ≤ F x / x := by
    rw [div_le_iff₀ hh, ← sub_div, div_le_iff₀ hx2, ident]
    calc
      _ ≤ (x - (1 - h) * x) * F x := (primitive_chord hF hneg).2
      _ = _ := by ring
  have hupp : F x / x ≤ (B ((1 + h) * x) / x ^ 2 - B x / x ^ 2) / h := by
    rw [le_div_iff₀ hh, ← sub_div, le_div_iff₀ hx2, ident]
    calc
      _ = ((1 + h) * x - x) * F x := by ring
      _ ≤ _ := (primitive_chord hF hpos).1
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [lt_of_lt_of_le hl hlow], by linarith [lt_of_le_of_lt hupp hu]⟩
