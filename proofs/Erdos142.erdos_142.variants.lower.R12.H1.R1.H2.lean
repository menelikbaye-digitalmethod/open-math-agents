import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H1_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R1.H2 := by
  intro C ε hC hε
  have hlog : Filter.Tendsto (fun N : ℕ => Real.log N) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [((tendsto_rpow_atTop hε).comp hlog).eventually_ge_atTop (2 * C * 2 ^ (1 + 2 * ε)),
    hlog.eventually_ge_atTop 1] with N h6 hL1 j hj
  have hL0 : 0 < Real.log N := by linarith
  have hx : Real.log N / 2 ≤ (2 ^ j : ℕ) := by
    have : ((2 ^ (j + 1) : ℕ) : ℝ) = 2 * (2 ^ j : ℕ) := by push_cast; ring
    nlinarith [Real.log_two_lt_d9, (by positivity : (0 : ℝ) ≤ (2 ^ j : ℕ))]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hpow : 2 * C * Real.log N ^ (1 + ε) ≤ ((2 ^ j : ℕ) : ℝ) ^ (1 + 2 * ε) := calc
    2 * C * Real.log N ^ (1 + ε)
      ≤ Real.log N ^ ε / 2 ^ (1 + 2 * ε) * Real.log N ^ (1 + ε) :=
        mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr h6) (by positivity)
    _ = (Real.log N / 2) ^ (1 + 2 * ε) := by
        rw [Real.div_rpow hL0.le (by norm_num), div_mul_eq_mul_div, ← Real.rpow_add hL0,
          show ε + (1 + ε) = 1 + 2 * ε by ring]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hx (by positivity)
  nlinarith [(by positivity : (0 : ℝ) ≤ N)]
