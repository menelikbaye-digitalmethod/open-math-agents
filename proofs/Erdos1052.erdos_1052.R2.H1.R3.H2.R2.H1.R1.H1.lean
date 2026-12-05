import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R1

-- Shorter proof (the first solve keeps its credit).
-- Take v_2 of prod (1 + p^a_p) = 2n; the p = 2 factor 1 + 2^a is odd, so the odd primes carry all of v_2(n) + 1.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R1.H1 := by
  intro n hn
  obtain ⟨h0, h⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod h0.ne'] at h
  have := congrArg (fun m => m.factorization 2) h
  rw [Nat.factorization_prod_apply fun p _ => by omega, Nat.factorization_mul two_ne_zero h0.ne', Finsupp.add_apply, Nat.prime_two.factorization_self, add_comm] at this
  rw [Finset.sum_filter, ← this]
  refine Finset.sum_congr rfl fun p hp => ?_
  split_ifs with h
  · rfl
  obtain rfl : p = 2 := not_not.1 h
  rw [Nat.factorization_eq_zero_of_not_dvd]
  rw [Nat.dvd_add_left (dvd_pow_self 2 (Nat.prime_two.factorization_pos_of_dvd h0.ne' (Nat.dvd_of_mem_primeFactors hp)).ne')]
  norm_num
