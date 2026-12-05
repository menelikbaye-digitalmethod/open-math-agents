import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R2

/- Compute 1 + p^e mod 3 from p mod 3 and the parity of e (4^k ≡ 1). -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R2.H1 := by
  intro p e
  have h4 : ∀ k : ℕ, 4 ^ k % 3 = 1 := by
    intro k; rw [Nat.pow_mod]; norm_num
  refine ⟨?_, ?_⟩
  · rintro ⟨hp, k, rfl⟩
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, hp, pow_succ, pow_mul,
      Nat.mul_mod, show (2:ℕ)^2 = 4 by norm_num, h4]
  · rintro (hp | ⟨hp, k, rfl⟩)
    · rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, hp]; simp
    · rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, hp, ← two_mul, pow_mul,
        show (2:ℕ)^2 = 4 by norm_num, h4]
      norm_num
