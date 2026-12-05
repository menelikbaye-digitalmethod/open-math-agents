import Mathlib

/-!
# A077767: Number of primes of form 4k+3 between n^2 and (n+1)^2.

Source: https://oeis.org/A077767
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A077767 (T. D. Noe, Nov 20 2002), Legendre conjecture
quoted in the first comment: Related to Legendre's conjecture that there is always a prime between
two consecutive squares.

Conventions:
* The sequence has offset 1 (data 1, 1, 1, 2, 1, 2, 1, 3, 1, 2, 3, 3, ...).
* The primes between n^2 and (n+1)^2 are those strictly between (the endpoints are squares, not
  primes, for n >= 1). The range is every integer n > 0. Two consecutive squares are n^2 and
  (n+1)^2.
-/

namespace OMA.S_oeis_a077767

/-- The conjecture recorded in A077767. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  sorry

end OMA.S_oeis_a077767
