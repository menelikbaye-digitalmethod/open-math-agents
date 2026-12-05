import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R2.H1 := by
  intro p e hp hp2 h
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have h4 : p ^ e % 4 = 1 := by
    rcases h with ⟨k, rfl⟩ | h
    · have h13 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      have hsq : p ^ 2 % 4 = 1 := by
        rw [Nat.pow_mod]; rcases h13 with h | h <;> simp [h]
      rw [← two_mul, pow_mul, Nat.pow_mod, hsq]; simp
    · rw [Nat.pow_mod, h]; simp
  obtain ⟨m, hm⟩ : ∃ m, 1 + p ^ e = 2 * m := ⟨(1 + p ^ e) / 2, by omega⟩
  have hmodd : ¬ 2 ∣ m := by omega
  have hm0 : m ≠ 0 := by omega
  rw [hm, Nat.factorization_mul (by norm_num) hm0]
  simp [Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hmodd]

