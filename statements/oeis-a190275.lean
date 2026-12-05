import Mathlib

/-!
# A190275: Semiprimes of the form p*(p^2 - p + 1).

Source: https://oeis.org/A190275
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A190275 (Giorgio Balzarotti, May 07 2011), Rassias
conjecture quoted in the comment: Rassias Conjecture (for any odd prime p there are primes q < r
such that p*q = q + r + 1)

Conventions:
* The sequence has offset 1 (data 6, 21, 301, 2041, 296341, 486877, 2666437, 3420301, 4304341,
  7152001, 38159521, 42387097, ...).
* The conjecture is stated for every prime p > 2 (odd prime); the two primes satisfy q < r and p*q
  = q + r + 1.
-/

namespace OMA.S_oeis_a190275

/-- The conjecture recorded in A190275. -/
theorem main : ∀ p : ℕ, p.Prime → 2 < p → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ p * q =
    q + r + 1 := by
  sorry

end OMA.S_oeis_a190275
