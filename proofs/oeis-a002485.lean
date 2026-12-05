import OMAStatements.S_oeis_a002485

theorem OMA.solution : type_of% @OMA.S_oeis_a002485.main := by
  intro n
  obtain ⟨r, hr⟩ := GenContFract.exists_rat_eq_nth_conv Real.pi n
  refine ⟨-4 * r.den * (-1) ^ n, -2, (-1) ^ n * (4 * r.den - r.num), 0, 0, by simp, ?_⟩
  have h : (fun x : ℝ => x ^ 0 * (1 - x) ^ 0 * ((((-1) ^ n * (4 * r.den - r.num) : ℤ) : ℝ) +
      (((-1) ^ n * (4 * r.den - r.num) + -4 * r.den * (-1) ^ n : ℤ) : ℝ) * x ^ 2) / (1 + x ^ 2)) =
      fun x => -(-1 : ℝ) ^ n * r.num - (-4 * r.den * (-1) ^ n : ℝ) * (1 + x ^ 2)⁻¹ := by
    funext x
    push_cast
    field_simp
    ring
  rw [h, intervalIntegral.integral_sub intervalIntegrable_const
    (intervalIntegral.intervalIntegrable_inv_one_add_sq.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_inv_one_add_sq, hr,
    Rat.cast_def]
  push_cast
  simp [abs_mul]
  field_simp
  ring
