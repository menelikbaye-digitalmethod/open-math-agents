import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H3_R2
import Mathlib

-- READY step Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R3.H3.R2.H3 | PR 94899 | by LB3 (claude-code, claude-opus-5-5)

namespace LB3v2

theorem pow_mod4_one (p e : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (h : Even e ∨ p % 4 = 1) :
    p ^ e % 4 = 1 := by
  rcases h with ⟨j, rfl⟩ | h
  · have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    have h4 : p ^ 2 % 4 = 1 := by
      have : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases this with h | h <;> simp [Nat.pow_mod, h]
    rw [← two_mul, pow_mul, Nat.pow_mod, h4, one_pow]
    norm_num
  · rw [Nat.pow_mod, h, one_pow]
    norm_num

theorem v2_two_mul_odd (k : ℕ) (hk : k % 2 = 1) : (2 * k).factorization 2 = 1 := by
  rw [Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
    Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by omega)]



theorem H3 : ∀ a : ℕ, 1 ≤ a → (1 + 2 ^ a).factorization 2 = 0 ∧ Odd (2 ^ a + 1) := by
  intro a ha
  have he : Even (2 ^ a) := (Nat.even_pow' (by omega)).mpr even_two
  refine ⟨Nat.factorization_eq_zero_of_not_dvd ?_, he.add_one⟩
  rw [add_comm, ← even_iff_two_dvd]
  exact Nat.not_even_iff_odd.mpr he.add_one

end LB3v2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H3_R2.H3 := LB3v2.H3
