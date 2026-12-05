import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2_H3_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2_H3_R3.H1 := by
  intro p e
  have h4 : ∀ k : ℕ, 4 ^ k % 3 = 1 := by
    intro k
    induction k with
    | zero => norm_num
    | succ n ih => rw [pow_succ]; omega
  have hmod : p ^ e % 3 = (p % 3) ^ e % 3 := Nat.pow_mod p e 3
  constructor
  · rintro ⟨hp, k, rfl⟩
    rw [hp] at hmod
    have h2 : (2 : ℕ) ^ (2 * k + 1) = 4 ^ k * 2 := by
      rw [pow_succ, pow_mul] <;> norm_num
    rw [h2] at hmod
    have h3 := h4 k
    omega
  · rintro (hp | ⟨hp, k, rfl⟩)
    · rw [hp, one_pow] at hmod
      omega
    · rw [hp] at hmod
      have h2 : (2 : ℕ) ^ (k + k) = 4 ^ k := by
        rw [← two_mul, pow_mul] <;> norm_num
      rw [h2] at hmod
      have h3 := h4 k
      omega
