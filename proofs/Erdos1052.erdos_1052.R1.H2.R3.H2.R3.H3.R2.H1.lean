import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R3_H3_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R3_H3_R2.H1 := by
  intro p e
  have h4 : ∀ k : ℕ, 4 ^ k % 3 = 1 := by
    intro k
    rw [Nat.pow_mod]
    norm_num
  have key : p ^ e % 3 = (p % 3) ^ e % 3 := Nat.pow_mod p e 3
  refine ⟨?_, ?_⟩
  · rintro ⟨hp, k, rfl⟩
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, key, hp, pow_succ, pow_mul,
      Nat.mul_mod, show (2:ℕ) ^ 2 = 4 by norm_num, h4]
  · rintro (hp | ⟨hp, k, rfl⟩)
    · rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, key, hp, one_pow]
      norm_num
    · rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, key, hp, ← two_mul, pow_mul,
        show (2:ℕ) ^ 2 = 4 by norm_num, h4]
      norm_num
