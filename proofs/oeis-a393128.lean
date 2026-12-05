import OMAStatements.S_oeis_a393128

open Real

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a393128.main) := by
  intro h
  obtain ⟨k, ⟨hk0, hk⟩, -⟩ := h 19069 (by norm_num)
  by_cases h : k < 19059
  · have : ⌊log (π * k)⌋ < (11 : ℕ) := Int.floor_lt.2 <| by
      rw [Int.cast_natCast, log_lt_iff_lt_exp (by positivity), ← exp_one_pow]
      nlinarith [pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 11, pi_lt_d6, (by norm_cast; omega : (k : ℝ) ≤ 19058)]
    omega
  · have : (11 : ℕ) ≤ ⌊log (π * k)⌋ := Int.le_floor.2 <| by
      rw [Int.cast_natCast, le_log_iff_exp_le (by positivity), ← exp_one_pow]
      nlinarith [pow_le_pow_left₀ (by positivity) exp_one_lt_d9.le 11, pi_gt_d6, (by norm_cast; omega : (19059 : ℝ) ≤ k)]
    omega
