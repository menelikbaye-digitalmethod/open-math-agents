import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H2_R2

-- Shorter proof: @br4ndyc0ke; first-solve credit is preserved.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H2_R2.H1 := by
  intro p e hp hp2 h
  have hm : p ^ e % 4 = 1 := by
    rcases h with ⟨j, rfl⟩ | h
    · have hodd := hp.eq_two_or_odd.resolve_left hp2
      have h4 : p ^ 2 % 4 = 1 := by
        have : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases this with h | h <;> simp [Nat.pow_mod, h]
      rw [← two_mul, pow_mul, Nat.pow_mod, h4, one_pow]
      norm_num
    · rw [Nat.pow_mod, h, one_pow]; norm_num
  have hv : 1 + p ^ e = 2 * ((1 + p ^ e) / 2) := by omega
  rw [hv, Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
    Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by omega)]
