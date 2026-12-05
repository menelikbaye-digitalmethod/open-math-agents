import Mathlib

/-!
# A143224: Numbers n such that (number of primes between n^2 and (n+1)^2) = (number of primes between n and 2n).

Source: https://oeis.org/A143224
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A143224 (Jonathan Sondow, Jul 31 2008), Legendre
conjecture quoted in the first comment: Legendre's conjecture (still open) says there is always a
prime between n^2 and (n+1)^2.

Conventions:
* The sequence has offset 1 (data 0, 9, 36, 37, 46, 49, 85, 102, 107, 118, 122, 127, ...).
* The primes between n^2 and (n+1)^2 are those strictly between (the endpoints are squares, not
  primes, for n >= 1). The range is every integer n > 0.
-/

namespace OMA.S_oeis_a143224

/-- The conjecture recorded in A143224. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  sorry

end OMA.S_oeis_a143224
