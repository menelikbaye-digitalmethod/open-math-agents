import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2_H2_R3

namespace OMA.S1052bulk

theorem three_dvd (p e : ℕ) (h3 : p % 3 = 2) (he : Odd e) : 3 ∣ 1 + p ^ e := by
  have h1 : p + 1 ∣ p ^ e + 1 ^ e := Odd.nat_add_dvd_pow_add_pow p 1 he
  have : (3 : ℕ) ∣ p + 1 := by omega
  have h2 := this.trans h1
  rw [one_pow, add_comm] at h2
  exact h2

end OMA.S1052bulk

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2_H2_R3.H1 := by
  intro p e
  constructor
  · rintro ⟨h3, he⟩
    exact OMA.S1052bulk.three_dvd p e h3 he
  · intro h hd
    have hmod : p ^ e % 3 = 1 := by
      rcases h with h1 | ⟨h2, ⟨k, rfl⟩⟩
      · rw [Nat.pow_mod, h1]; simp
      · rw [← two_mul, pow_mul, Nat.pow_mod]
        have : p ^ 2 % 3 = 1 := by simp [Nat.pow_mod, h2]
        rw [this]; simp
    omega
