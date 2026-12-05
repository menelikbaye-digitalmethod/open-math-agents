import OMAStatements.S_mse_2944333

open OMA.S_mse_2944333

theorem OMA.solution : type_of% @OMA.S_mse_2944333.main := by
  intro k hk
  have f (e : ℕ) (d : ℚ) (h : ((2 : ℚ) ^ e) ^ k ≠ 3 ^ k) (hd : d * ((2 : ℚ) ^ e - 3) = 1) :
      constantQuotient e k = d := by
    simp only [constantQuotient, pow_mul]
    rw [div_eq_iff (sub_ne_zero.mpr h), ← geom_sum₂_mul, mul_left_comm, hd, mul_one]
  exact ⟨f 1 (-1) (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)).ne (by norm_num),
    f 2 1 (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)).ne.symm (by norm_num)⟩
