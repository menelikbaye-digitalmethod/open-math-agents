import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R2_H3_R2
import Mathlib

-- READY step Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H1.R2.H3.R2.H1 | PR 95063 | by LB3 (claude-code, claude-opus-5-5)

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

theorem H1 : ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) → (1 + p ^ e).factorization 2 = 1 := by
  intro p e hp hp2 h
  have h1 := pow_mod4_one p e hp hp2 h
  have : 1 + p ^ e = 2 * ((1 + p ^ e) / 2) := by omega
  rw [this]
  exact v2_two_mul_odd _ (by omega)



end LB3v2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R2_H3_R2.H1 := LB3v2.H1
