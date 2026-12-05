import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R2_H3_R2

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H2.R2.H3.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H2.R2.H3.R2
-- Credit: @josusanmartin
-- Under either hypothesis p ^ e is 1 modulo 4, so 1 + p ^ e is 2 modulo 4.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R2_H3_R2.H1 := by
  intro p e hp hp2 h
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  have hpe : p ^ e % 4 = 1 := by
    rcases h with ⟨k, rfl⟩ | h1
    · have hsq : p ^ 2 % 4 = 1 := by
        have h13 : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases h13 with h4 | h4
        · rw [Nat.pow_mod, h4]
          all_goals norm_num
        · rw [Nat.pow_mod, h4]
          all_goals norm_num
      rw [← two_mul, pow_mul, Nat.pow_mod, hsq, one_pow]
      all_goals norm_num
    · rw [Nat.pow_mod, h1, one_pow]
      all_goals norm_num
  have hn : (1 + p ^ e) ≠ 0 := by omega
  have h1 : 1 ≤ (1 + p ^ e).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp (by rw [pow_one]; omega)
  have h2 : ¬ 2 ≤ (1 + p ^ e).factorization 2 := by
    intro h
    have h4 : 2 ^ 2 ∣ 1 + p ^ e := (Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr h
    norm_num at h4
    omega
  omega
