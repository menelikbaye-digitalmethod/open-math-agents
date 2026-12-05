import OMAReductions.R_Erdos535_erdos_535_R3

open Filter Real

theorem OMA.solution : OMA.R_Erdos535_erdos_535_R3.H1 := by
  intro h r hr
  obtain ⟨C, hC⟩ := h r hr
  refine ⟨(2 * C + 1 : ℕ), by positivity, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 16] with N hN hN16
  set M := Nat.log 2 (Nat.log 2 N)
  have hlog2N_ge4 : 4 ≤ Nat.log 2 N := by
    have : 2 ^ 4 ≤ N := by norm_num; omega
    exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr this
  have hM_ge2 : 2 ≤ M := by
    have : 2 ^ 2 ≤ Nat.log 2 N := by norm_num; omega
    exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr this
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlogN_gt1 : 1 < Real.log (N : ℝ) := by
    have h1 : Real.exp 1 < 16 := by
      have := Real.exp_one_lt_d9; linarith
    have h2 : Real.exp 1 < (N : ℝ) := lt_of_lt_of_le h1 (by exact_mod_cast hN16)
    have := Real.log_lt_log (Real.exp_pos 1) h2
    rwa [Real.log_exp] at this
  have hloglogN_pos : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos hlogN_gt1
  -- Show log N < Nat.log 2 N + 1
  have hlog2_lt1 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hlogN_lt : Real.log (N : ℝ) < ((Nat.log 2 N + 1 : ℕ) : ℝ) := by
    have hpow : (N : ℝ) < (2 : ℝ) ^ (Nat.log 2 N + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
    calc Real.log (N : ℝ)
        < Real.log ((2 : ℝ) ^ (Nat.log 2 N + 1)) := Real.log_lt_log hN_pos hpow
      _ = ((Nat.log 2 N + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 _
      _ < ((Nat.log 2 N + 1 : ℕ) : ℝ) * 1 := by
          exact mul_lt_mul_of_pos_left hlog2_lt1 (by positivity)
      _ = ((Nat.log 2 N + 1 : ℕ) : ℝ) := mul_one _
  -- Show log (log N) < 2 * M
  have hloglogN_lt : Real.log (Real.log (N : ℝ)) < 2 * (M : ℝ) := by
    have hpow2 : ((Nat.log 2 N : ℕ) : ℝ) < (2 : ℝ) ^ (M + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.log 2 N)
    have hpow3 : ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (M + 1) := by
      have : Nat.log 2 N + 1 ≤ 2 ^ (M + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.log 2 N)
      exact_mod_cast this
    have hlt2 : Real.log (N : ℝ) < (2 : ℝ) ^ (M + 1) := lt_of_lt_of_le hlogN_lt hpow3
    calc Real.log (Real.log (N : ℝ))
        < Real.log ((2 : ℝ) ^ (M + 1)) := Real.log_lt_log hlogN_pos hlt2
      _ = ((M + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 _
      _ < ((M + 1 : ℕ) : ℝ) * 1 := mul_lt_mul_of_pos_left hlog2_lt1 (by positivity)
      _ = (M : ℝ) + 1 := by push_cast; ring
      _ ≤ 2 * (M : ℝ) := by
          have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge2
          linarith
  by_cases hf0 : Erdos535.f r N = 0
  · rw [hf0, Nat.cast_zero]
    exact Real.rpow_nonneg hN_pos.le _
  · have hf_pos : (0 : ℝ) < (Erdos535.f r N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hf0
    have hpow_r : (Erdos535.f r N : ℝ) ^ M ≤ (N : ℝ) ^ C := by exact_mod_cast hN
    have hlog_le : (M : ℝ) * Real.log (Erdos535.f r N : ℝ) ≤ (C : ℝ) * Real.log (N : ℝ) := by
      have h1 := Real.log_le_log (pow_pos hf_pos M) hpow_r
      rwa [Real.log_pow, Real.log_pow] at h1
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hgoal_log : Real.log (Erdos535.f r N : ℝ) ≤
        (((2 * C + 1 : ℕ) : ℝ) / Real.log (Real.log (N : ℝ))) * Real.log (N : ℝ) := by
      have h1 : Real.log (Erdos535.f r N : ℝ) ≤ ((C : ℝ) / (M : ℝ)) * Real.log (N : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hM_pos, mul_comm]
        exact hlog_le
      have h2 : (C : ℝ) / (M : ℝ) ≤ ((2 * C + 1 : ℕ) : ℝ) / Real.log (Real.log (N : ℝ)) := by
        rw [div_le_div_iff₀ hM_pos hloglogN_pos]
        have hC_nonneg : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
        push_cast
        nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_right h2 hlogN_pos.le)
    rw [Real.rpow_def_of_pos hN_pos]
    have hexp := Real.exp_le_exp.mpr hgoal_log
    rwa [Real.exp_log hf_pos, mul_comm] at hexp
