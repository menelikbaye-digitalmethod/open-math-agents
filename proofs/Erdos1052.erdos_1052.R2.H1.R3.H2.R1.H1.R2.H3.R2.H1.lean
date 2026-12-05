import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R2_H3_R2

-- Step Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R2.H3.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R2.H3.R2
-- Credit: @benfavre
-- H1 := ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) → (1 + p ^ e).factorization 2 = 1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R2_H3_R2.H1 := by
  intro p e hp hp2 he
  have hodd : p % 2 = 1 := by
    have := hp.eq_one_or_self_of_dvd 2
    by_contra h
    have h2 : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    rcases this h2 with h | h <;> omega
  have hmod : p ^ e % 4 = 1 := by
    rcases he with ⟨k, rfl⟩ | h4
    · have hsq : p ^ 2 % 4 = 1 := by
        have : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rw [Nat.pow_mod]
        rcases this with h | h <;> rw [h]
      rw [show k + k = 2 * k by ring, pow_mul, Nat.pow_mod, hsq, one_pow]
      norm_num
    · rw [Nat.pow_mod, h4, one_pow]
      norm_num
  have h2 : 1 + p ^ e = 2 * ((1 + p ^ e) / 2) := by omega
  have hm : ¬ 2 ∣ (1 + p ^ e) / 2 := by omega
  have hm0 : (1 + p ^ e) / 2 ≠ 0 := by omega
  rw [h2, Nat.factorization_mul (by norm_num) hm0, Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hm]
