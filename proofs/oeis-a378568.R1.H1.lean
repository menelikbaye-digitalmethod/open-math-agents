import OMAReductions.R_oeis_a378568_R1

-- Step oeis-a378568.R1.H1: hypothesis H1 of reduction oeis-a378568.R1

/-! Nat.log 2 n * log 2 <= log n (from 2^(Nat.log 2 n) <= n), so IsBigO.of_bound with constant C / log 2. -/

theorem OMA.solution : OMA.R_oeis_a378568_R1.H1 := by
  rintro ⟨C, hC⟩
  apply Asymptotics.IsBigO.of_bound ((C : ℝ) / Real.log 2)
  filter_upwards [hC, Filter.eventually_ge_atTop 1] with n hn hn1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnlog : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    have h0 := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have h' : ((2:ℝ) ^ Nat.log 2 n) ≤ n := by exact_mod_cast h0
    have h2 := Real.log_le_log (by positivity) h'
    rwa [Real.log_pow] at h2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hn1 : (1:ℝ) ≤ n))]
  calc (OMA.S_oeis_a378568.a n : ℝ) ≤ C * Nat.log 2 n := by exact_mod_cast hn
    _ ≤ C / Real.log 2 * Real.log n := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2, mul_assoc]
      exact mul_le_mul_of_nonneg_left hnlog (by positivity)
