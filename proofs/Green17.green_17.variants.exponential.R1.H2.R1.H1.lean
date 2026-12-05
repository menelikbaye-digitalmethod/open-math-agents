import OMAReductions.R_Green17_green_17_variants_exponential_R1_H2_R1

-- Step Green17.green_17.variants.exponential.R1.H2.R1.H1: hypothesis H1 of reduction Green17.green_17.variants.exponential.R1.H2.R1
-- Credit: @brunopjacob
-- H1 := 

theorem OMA.solution : OMA.R_Green17_green_17_variants_exponential_R1_H2_R1.H1 := by
  rintro ⟨k, hk, h⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  refine ⟨1 / (k : ℝ), by positivity, ?_, ?_⟩
  · rw [div_lt_one hk0]
    exact_mod_cast (by omega : 1 < k)
  · rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, hn, hA⟩ := h N
    refine ⟨n, hn, fun A hle => hA A ?_⟩
    have hkn : (0 : ℝ) < (k : ℝ) ^ n := pow_pos hk0 n
    have e : (1 / (k : ℝ)) * k = 1 := one_div_mul_cancel hk0.ne'
    have hc : ((3 * (k - 1) : ℕ) : ℝ) = 3 * ((k : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]
      norm_num
    have hb : (1 - 1 / (k : ℝ)) * 3 * k = ((3 * (k - 1) : ℕ) : ℝ) := by
      rw [hc]
      linear_combination (-3 : ℝ) * e
    have h1 : (1 - 1 / (k : ℝ)) ^ n * 3 ^ n * (k : ℝ) ^ n = ((3 * (k - 1) : ℕ) : ℝ) ^ n := by
      rw [← mul_pow, ← mul_pow, hb]
    have h2 : ((3 * (k - 1) : ℕ) : ℝ) ^ n ≤ (A.card : ℝ) * (k : ℝ) ^ n := by
      rw [← h1]
      exact mul_le_mul_of_nonneg_right hle hkn.le
    exact_mod_cast h2
