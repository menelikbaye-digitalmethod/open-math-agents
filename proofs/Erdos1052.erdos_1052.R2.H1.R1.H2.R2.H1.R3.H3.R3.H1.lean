import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R3_H3_R3

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R3.H3.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R3.H3.R3
-- Credit: @josusanmartin
-- Residues of p ^ e modulo 3.

lemma oma_two_pow_even_mod_three (k : ℕ) : 2 ^ (2 * k) % 3 = 1 := by
  rw [pow_mul, Nat.pow_mod]
  norm_num

lemma oma_three_dvd (p e : ℕ) (hp : p % 3 = 2) (he : Odd e) : 3 ∣ 1 + p ^ e := by
  obtain ⟨k, rfl⟩ := he
  have h : p ^ (2 * k + 1) % 3 = 2 := by
    rw [Nat.pow_mod, hp, pow_succ, Nat.mul_mod, oma_two_pow_even_mod_three k]
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R3_H3_R3.H1 := by
  intro p e
  constructor
  · rintro ⟨hp, he⟩
    exact oma_three_dvd p e hp he
  · intro h hdvd
    rcases h with hp | ⟨hp, k, rfl⟩
    · have h1 : p ^ e % 3 = 1 := by
        rw [Nat.pow_mod, hp, one_pow]
        all_goals norm_num
      omega
    · have h1 : p ^ (k + k) % 3 = 1 := by
        rw [Nat.pow_mod, hp, ← two_mul, oma_two_pow_even_mod_three k]
      omega
