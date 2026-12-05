import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1_H4_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R3.H2.R3.H3.R1.H4.R3.H1
-- For an odd prime p and an exponent e that is even (or any e when p = 1 mod 4),
-- p ^ e = 1 mod 4, hence 1 + p ^ e = 2 mod 4 and its 2-adic valuation is exactly 1.

namespace OMA.Erdos1052Step

theorem pow_mod_four (p e : ℕ) (hp2 : p % 2 = 1) (h : Even e ∨ p % 4 = 1) :
    p ^ e % 4 = 1 := by
  rcases h with ⟨k, rfl⟩ | h
  · have hsq : (p * p) % 4 = 1 := by
      have : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases this with h1 | h1 <;> simp [Nat.mul_mod, h1]
    rw [← two_mul, pow_mul, Nat.pow_mod, sq, hsq]
    simp
  · rw [Nat.pow_mod, h]
    simp

theorem factorization_two_eq_one (n : ℕ) (hn : n % 4 = 2) : n.factorization 2 = 1 := by
  rw [Nat.factorization_def n Nat.prime_two]
  have h : n = 2 * (2 * (n / 4) + 1) := by omega
  rw [h, padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num),
    padicValNat.eq_zero_of_not_dvd (by omega)]

end OMA.Erdos1052Step

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1_H4_R3.H1 := by
  intro p e hp hne h
  have hp2 : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hne)
  apply OMA.Erdos1052Step.factorization_two_eq_one
  have := OMA.Erdos1052Step.pow_mod_four p e hp2 h
  omega
