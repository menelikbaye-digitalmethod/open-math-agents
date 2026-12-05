import OMAReductions.R_MinimalPrime_base_seventeen_f19_family_minimal_prime_question_R1_H2_R1

-- Step MinimalPrime.base_seventeen_f19_family_minimal_prime_question.R1.H2.R1.H1: hypothesis H1 of reduction MinimalPrime.base_seventeen_f19_family_minimal_prime_question.R1.H2.R1
-- Credit: @brunopjacob
-- H1 := 

theorem OMA.geom17 (n : ℕ) : 16 * ∑ i ∈ Finset.range n, 17 ^ i + 1 = 17 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem OMA.solution :
    OMA.R_MinimalPrime_base_seventeen_f19_family_minimal_prime_question_R1_H2_R1.H1 := by
  rintro ⟨t, ht⟩
  refine ⟨t, ?_⟩
  have hg := OMA.geom17 (6 * t + 3)
  have e : (4105 * 17 ^ (6 * t + 3) - 9) / 16 =
      256 * 17 ^ (6 * t + 3) + 9 * ∑ i ∈ Finset.range (6 * t + 3), 17 ^ i := by
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    omega
  rw [e]
  exact ht
