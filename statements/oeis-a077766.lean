import Mathlib

/-!
# A077766: Number of primes of form 4k+1 between n^2 and (n+1)^2.

Source: https://oeis.org/A077766
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A077766 (T. D. Noe, Nov 20 2002), Legendre conjecture
quoted in the first comment: Related to Legendre's conjecture that there is always a prime between
two consecutive squares.

Conventions:
* The sequence has offset 1 (data 0, 1, 1, 1, 1, 2, 2, 1, 2, 3, 1, 2, ...).
* The primes between n^2 and (n+1)^2 are those strictly between (the endpoints are squares, not
  primes, for n >= 1). The range is every integer n > 0. Two consecutive squares are n^2 and
  (n+1)^2.
-/

namespace OMA.S_oeis_a077766

/-- The conjecture recorded in A077766. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  sorry

end OMA.S_oeis_a077766
