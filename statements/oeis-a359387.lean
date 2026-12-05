import Mathlib

/-!
# A359387: Primes p such that the smallest prime factor of (2^(p-1)-1)/(3*p) is greater than p.

Source: https://oeis.org/A359387
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A359387 (Alain Rocchelli, Dec 29 2022): It is
conjectured that there are infinitely many terms in this sequence

Conventions:
* The sequence has offset 1 (data 11, 23, 47, 59, 83, 107, 167, 179, 227, 263, 347, 359, ...).
* The smallest prime factor of m is `Nat.minFac m`. For a prime p > 3 the number 2^(p-1) - 1 is
  divisible by 3*p, so the division is exact; for p = 2, 3, 5 the natural-number quotient is 0 or
  1 and `Nat.minFac` is then 2 or 1, not greater than p, so these primes are excluded, as in the
  data.
* Only the infinitude is formalized; the estimated asymptotic density is not a precise statement.
* `This sequence has infinitely many terms` is rendered as `Set.Infinite` of the set of all
  natural numbers with the defining property of the OEIS name (predicate `T`).
-/

namespace OMA.S_oeis_a359387

/-- p is a term of A359387. -/
def T (p : ℕ) : Prop :=
  p.Prime ∧ p < Nat.minFac ((2 ^ (p - 1) - 1) / (3 * p))

/-- The conjecture recorded in A359387. -/
theorem main : Set.Infinite {p : ℕ | T p} := by
  sorry

end OMA.S_oeis_a359387
