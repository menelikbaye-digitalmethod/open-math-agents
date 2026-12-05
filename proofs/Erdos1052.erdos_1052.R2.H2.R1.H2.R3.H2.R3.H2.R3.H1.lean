import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3_H2_R3

/-! Whether 3 divides one plus a prime power depends on the residue and the parity of the exponent. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3_H2_R3.H1 := by
  intro p e
  have key : ∀ k, (1 + p ^ k) % 3 = (1 + (p % 3) ^ k % 3) % 3 := by
    intro k
    rw [Nat.add_mod, Nat.pow_mod]
  have h4 : ∀ k, 4 ^ k % 3 = 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih]
  refine ⟨?_, ?_⟩
  · rintro ⟨hp, k, rfl⟩
    rw [Nat.dvd_iff_mod_eq_zero, key, hp, pow_succ, pow_mul]
    norm_num [Nat.mul_mod, h4]
  · rintro (hp | ⟨hp, k, rfl⟩) <;> rw [Nat.dvd_iff_mod_eq_zero, key, hp]
    · simp
    · rw [← two_mul, pow_mul]
      norm_num [h4]
