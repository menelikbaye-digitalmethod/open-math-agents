import Mathlib

namespace OMA.S_mo_276994

theorem main : ∀ n : ℕ, 0 < n →
    2 ^ n.primeFactors.card ≤ n.divisors.card ∧ n.divisors.card ^ 2 < 4 * n := by
  sorry

end OMA.S_mo_276994
