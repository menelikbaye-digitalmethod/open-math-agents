import Mathlib

namespace OMA.S_mo_81729

/-- Mersenne quasi-primes, https://mathoverflow.net/questions/81729.
With “few” taken to mean at most three positive divisors, the Mersenne
numbers greater than one with few divisors are exactly the Mersenne primes. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ((2^n - 1).divisors.card ≤ 3 ↔ Nat.Prime (2^n - 1)) := by
  sorry

end OMA.S_mo_81729
