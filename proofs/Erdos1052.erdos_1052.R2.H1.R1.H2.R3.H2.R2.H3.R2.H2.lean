import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R2_H3_R2

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H2.R2.H3.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H2.R2.H3.R2
-- Credit: @josusanmartin
-- An odd power of a prime that is 3 modulo 4 is 3 modulo 4, so 4 divides 1 + p ^ e.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R2_H3_R2.H2 := by
  intro p e _ _ h3 he
  obtain ⟨k, rfl⟩ := he
  have hsq : p ^ 2 % 4 = 1 := by
    rw [Nat.pow_mod, h3]
    all_goals norm_num
  have hpe : p ^ (2 * k + 1) % 4 = 3 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, hsq, one_pow, h3]
    all_goals norm_num
  have hn : (1 + p ^ (2 * k + 1)) ≠ 0 := by omega
  apply (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp
  norm_num
  omega
