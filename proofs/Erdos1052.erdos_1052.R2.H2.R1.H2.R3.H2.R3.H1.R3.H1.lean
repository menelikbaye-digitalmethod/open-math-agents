import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3_H1_R3
import Mathlib

namespace OMA.Fable

theorem two_pow_even_mod3 (k : ℕ) : 2 ^ (k + k) % 3 = 1 := by
  rw [← two_mul, pow_mul, Nat.pow_mod]
  norm_num

theorem two_pow_odd_mod3 (k : ℕ) : 2 ^ (2 * k + 1) % 3 = 2 := by
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

theorem mod3_facts (p e : ℕ) : (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧
    ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e) := by
  constructor
  · rintro ⟨hp, k, rfl⟩
    have h : p ^ (2 * k + 1) % 3 = 2 := by
      rw [Nat.pow_mod, hp]
      exact two_pow_odd_mod3 k
    omega
  · rintro (hp | ⟨hp, k, rfl⟩)
    · have h : p ^ e % 3 = 1 := by
        rw [Nat.pow_mod, hp]
        norm_num
      omega
    · have h : p ^ (k + k) % 3 = 1 := by
        rw [Nat.pow_mod, hp]
        exact two_pow_even_mod3 k
      omega

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3_H1_R3.H1 := by
  intro p e
  exact OMA.Fable.mod3_facts p e
