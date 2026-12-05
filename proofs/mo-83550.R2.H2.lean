import OMAReductions.R_mo_83550_R2

theorem OMA.solution : OMA.R_mo_83550_R2.H2 := by
  intro x
  let z := round x
  let y := Real.pi * (x - (z : ℝ))
  have hy : |y| = Real.pi * |x - (z : ℝ)| := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
  have hhalf : |y| ≤ Real.pi / 2 := by
    rw [hy, ← mul_one_div]
    exact mul_le_mul_of_nonneg_left (abs_sub_round x) Real.pi_pos.le
  have hs : |Real.sin y| = |Real.sin (Real.pi * x)| := by
    rw [show y = Real.pi * x - (z : ℝ) * Real.pi by dsimp [y]; ring,
      Real.sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have h := Real.mul_abs_le_abs_sin hhalf
  rw [hy, hs] at h
  calc
    2 * |x - (z : ℝ)| = 2 / Real.pi * (Real.pi * |x - (z : ℝ)|) := by field_simp
    _ ≤ _ := h
