import OMAStatements.S_mo_265318

theorem OMA.solution : type_of% @OMA.S_mo_265318.main := by
  have h1 : (∫ t : ℝ in (0 : ℝ)..(2 / 3 : ℝ), t ^ 2) = 8 / 81 := by
    norm_num [integral_pow]
  have h2 : (∫ t : ℝ in (2 / 3 : ℝ)..1, (-2 * t ^ 2 + 4 * t - 4 / 3)) = 16 / 81 := by
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_add]
    · have hh : (∫ x : ℝ in (2 / 3 : ℝ)..1, 4 * x) = 10 / 9 := by
        rw [intervalIntegral.integral_const_mul, integral_id]
        norm_num
      norm_num [intervalIntegral.integral_const_mul, integral_pow, hh]
    all_goals apply Continuous.intervalIntegrable <;> fun_prop
  rw [h1, h2]
  norm_num