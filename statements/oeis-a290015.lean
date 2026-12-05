import Mathlib

/-!
# A290015: Brazilian numbers which have exactly two Brazilian representations.

Source: https://oeis.org/A290015
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A290015 (Bernard Schott, Jul 17 2017), consequence of
the Goormaghtigh conjecture stated in the comment: Following the Goormaghtigh conjecture, only two
primes, 31 and 8191, which are both Mersenne numbers, are Brazilian in two different bases
(A119598).

Conventions:
* The sequence has offset 1 (data 15, 18, 21, 26, 28, 30, 31, 32, 44, 45, 50, 52, ...).
* A repunit with three or more digits in base b >= 2 is 1 + b + ... + b^(k-1) = Sum_(i<k) b^i with
  k >= 3 (a Brazilian representation).
* The statement says that a prime that is such a repunit for two different bases b != c is 31 or
  8191 (that 31 and 8191 are such primes is a finite check, not part of the statement).
-/

namespace OMA.S_oeis_a290015

/-- The conjecture recorded in A290015. -/
theorem main : ∀ p b c k l : ℕ, p.Prime → 2 ≤ b → 2 ≤ c → b ≠ c → 3 ≤ k → 3 ≤ l →
    p = ∑ i ∈ Finset.range k, b ^ i → p = ∑ i ∈ Finset.range l, c ^ i → p = 31 ∨ p = 8191 := by
  sorry

end OMA.S_oeis_a290015
