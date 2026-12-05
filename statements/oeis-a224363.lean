import Mathlib

/-!
# A224363: Primes p such that there are no squares between p and the prime following p.

Source: https://oeis.org/A224363
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A224363 (César Aguilera, Apr 04 2013), Legendre
conjecture quoted in the first comment: Legendre's Conjecture states that there is a prime between
n^2 and (n+1)^2 for every integer n > 0

Conventions:
* The sequence has offset 1 (data 2, 5, 11, 17, 19, 29, 37, 41, 43, 53, 59, 67, ...).
* The primes between n^2 and (n+1)^2 are those strictly between (the endpoints are squares, not
  primes, for n >= 1). The range is every integer n > 0.
-/

namespace OMA.S_oeis_a224363

/-- The conjecture recorded in A224363. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  sorry

end OMA.S_oeis_a224363
