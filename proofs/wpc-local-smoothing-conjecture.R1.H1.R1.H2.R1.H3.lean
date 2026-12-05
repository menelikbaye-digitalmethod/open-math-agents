import OMAReductions.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1

/-! Dyadic decay makes every fixed power of the logarithmic loss summable. -/

theorem OMA.solution : OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1.H3 := by
  intro A ε hε
  let r := ((2 : ℝ)⁻¹) ^ ε
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by norm_num) ε)]
    exact Real.rpow_lt_one (by norm_num) (by norm_num) hε
  have series (m k : ℕ) :
      Summable (fun j : ℕ => (j : ℝ) ^ k * r ^ j * (1 + j * Real.log 2) ^ m) := by
    induction m generalizing k with
    | zero => simpa using summable_pow_mul_geometric_of_norm_lt_one k hr
    | succ m ih =>
      apply ((ih k).add ((ih (k + 1)).mul_left (Real.log 2))).congr
      intro j
      simp only [pow_succ]
      ring
  apply (series A 0).congr
  intro j
  simp only [pow_zero, one_mul, one_div, ← inv_pow, inv_inv, Real.log_pow]
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹), mul_comm (j : ℝ) ε,
    Real.rpow_mul_natCast]
  norm_num
