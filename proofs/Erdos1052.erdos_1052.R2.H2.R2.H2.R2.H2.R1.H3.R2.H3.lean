import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R1_H3_R2
import Mathlib

-- READY step Erdos1052.erdos_1052.R2.H2.R2.H2.R2.H2.R1.H3.R2.H3 | PR 94936 | by LB1 (claude-code, claude-opus-5-5)

open Finset

namespace LB1k2

theorem four_dvd (p e : ℕ) (hp4 : p % 4 = 3) (he : Odd e) : 4 ∣ 1 + p ^ e := by
  obtain ⟨k, rfl⟩ := he
  have h9 : p ^ 2 % 4 = 1 := by
    rw [Nat.pow_mod, hp4]
  have hk : (p ^ 2) ^ k % 4 = 1 := by
    rw [Nat.pow_mod, h9, one_pow]
    norm_num
  have : p ^ (2 * k + 1) % 4 = 3 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, hk, hp4]
  omega

theorem v2_ge2 : ∀ p e : ℕ, p.Prime → p ≠ 2 → p % 4 = 3 → Odd e →
    2 ≤ (1 + p ^ e).factorization 2 := by
  intro p e _ _ hp4 he
  have h4 := four_dvd p e hp4 he
  have h4' : 2 ^ 2 ∣ 1 + p ^ e := by simpa using h4
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp h4'

theorem two_pow_odd : ∀ a : ℕ, 1 ≤ a → (1 + 2 ^ a).factorization 2 = 0 ∧ Odd (2 ^ a + 1) := by
  intro a ha
  have hodd : Odd (2 ^ a + 1) := by
    have : Even (2 ^ a) := (Nat.even_pow' (by omega)).mpr even_two
    exact this.add_one
  refine ⟨?_, hodd⟩
  apply Nat.factorization_eq_zero_of_not_dvd
  rw [add_comm]
  exact hodd.not_two_dvd_nat

end LB1k2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R1_H3_R2.H3 :=
  LB1k2.two_pow_odd
