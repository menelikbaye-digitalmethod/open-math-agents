import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H1_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R2_H1_R1.H3 := by
  intro C
  have h := tendsto_pow_const_div_const_pow_of_one_lt C (r := 2) (by norm_num)
  filter_upwards [h.eventually_le_const (show (0 : ℝ) < 1 / 3 ^ C by positivity)] with j hj
  have hbound := (div_le_div_iff₀ (show (0 : ℝ) < 2 ^ j by positivity)
    (show (0 : ℝ) < 3 ^ C by positivity)).mp hj
  rw [mul_pow, mul_comm]
  exact_mod_cast (by simpa using hbound : (j : ℝ) ^ C * 3 ^ C ≤ 2 ^ j)
