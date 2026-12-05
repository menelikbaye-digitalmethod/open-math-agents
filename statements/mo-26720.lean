import Mathlib

/-!
# A cyclic equation in distinct odd prime powers

Source: https://mathoverflow.net/questions/26720
Author: Francis Davey

The three bases are pairwise distinct odd primes, and all three
exponents are strictly greater than one. The statement asks whether
the three indicated sums can coincide.
-/

namespace OMA.S_mo_26720

theorem main :
    ∃ a b c l m n : ℕ,
      a.Prime ∧ b.Prime ∧ c.Prime ∧ Odd a ∧ Odd b ∧ Odd c ∧
      a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ 1 < l ∧ 1 < m ∧ 1 < n ∧
      a + b ^ m = b + c ^ n ∧ b + c ^ n = c + a ^ l := by
  sorry

end OMA.S_mo_26720
