import Mathlib

/-!
# A143225: Number of primes between n^2 and (n+1)^2, if equal to the number of primes between n and 2n.

Source: https://oeis.org/A143225
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A143225 (Jonathan Sondow, Jul 31 2008), Legendre
conjecture quoted in the first comment: Legendre's conjecture (still open) says there is always a
prime between n^2 and (n+1)^2.

Conventions:
* The sequence has offset 1 (data 0, 3, 9, 9, 10, 10, 16, 20, 19, 21, 23, 23, ...).
* The primes between n^2 and (n+1)^2 are those strictly between (the endpoints are squares, not
  primes, for n >= 1). The range is every integer n > 0.
-/

namespace OMA.S_oeis_a143225

/-- The conjecture recorded in A143225. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  sorry

end OMA.S_oeis_a143225
