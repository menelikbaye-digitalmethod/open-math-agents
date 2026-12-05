import Mathlib

/-!
# A143226: Numbers n such that there are more primes between n and 2n than between n^2 and (n+1)^2.

Source: https://oeis.org/A143226
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A143226 (Jonathan Sondow, Jul 31 2008), Legendre
conjecture quoted in the first comment: Legendre's conjecture (still open) says there is always a
prime between n^2 and (n+1)^2.

Conventions:
* The sequence has offset 1 (data 42, 55, 56, 58, 69, 77, 80, 119, 136, 137, 143, 145, ...).
* The primes between n^2 and (n+1)^2 are those strictly between (the endpoints are squares, not
  primes, for n >= 1). The range is every integer n > 0.
-/

namespace OMA.S_oeis_a143226

/-- The conjecture recorded in A143226. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  sorry

end OMA.S_oeis_a143226
