import OMAReductions.R_Erdos968_erdos_968_variants_infinite_increasingTriples_R1

/-! The normalized n-th prime is at most twice the logarithm of the n-th prime. With
m the n-th prime, exactly n + 1 primes are at most m, and the explicit Chebyshev lower
bound gives (n + 1) log m at least m log 2 - log (m + 1), which exceeds m / 2 from
m = 18 on. The original proof is credited to marcusbuffett. -/

theorem OMA.solution :
    OMA.R_Erdos968_erdos_968_variants_infinite_increasingTriples_R1.H2 := by
  filter_upwards [Filter.eventually_ge_atTop 18] with n hn
  let m := Nat.nth Nat.Prime n
  have hm : (18 : ℝ) ≤ m := by
    exact_mod_cast hn.trans ((Nat.le_add_right n 2).trans (Nat.add_two_le_nth_prime n))
  have hp : Nat.primeCounting m = n + 1 :=
    Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime n
  have h := Chebyshev.pi_ge m
  rw [div_le_iff₀ (Real.log_pos (by linarith)), hp] at h
  push_cast at h
  have hl := Real.log_le_sub_one_of_pos (show 0 < ((m : ℝ) + 1) / 8 by positivity)
  rw [Real.log_div (by positivity) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num,
    Real.log_pow] at hl
  have h₂ := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg m)
  change (m : ℝ) / ((n : ℝ) + 1) ≤ _
  apply (div_le_iff₀ (by positivity)).2
  linarith [Real.log_two_lt_d9]
