import Mathlib

/-!
# A361914: Primes that are repunits with three or more digits for exactly one base b >= 2.

Source: https://oeis.org/A361914
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A361914 (Bernard Schott, Mar 29 2023), consequence of
the Goormaghtigh conjecture stated in the comment: according to the Goormaghtigh conjecture
(link), 31 and 8191 which are both Mersenne numbers, are the only primes which are Brazilian in
two different bases.

Conventions:
* The sequence has offset 1 (data 7, 13, 43, 73, 127, 157, 211, 241, 307, 421, 463, 601, ...).
* A repunit with three or more digits in base b >= 2 is 1 + b + ... + b^(k-1) = Sum_(i<k) b^i with
  k >= 3 (a Brazilian representation).
* The statement says that a prime that is such a repunit for two different bases b != c is 31 or
  8191 (that 31 and 8191 are such primes is a finite check, not part of the statement).
-/

namespace OMA.S_oeis_a361914

/-- The conjecture recorded in A361914. -/
theorem main : ∀ p b c k l : ℕ, p.Prime → 2 ≤ b → 2 ≤ c → b ≠ c → 3 ≤ k → 3 ≤ l →
    p = ∑ i ∈ Finset.range k, b ^ i → p = ∑ i ∈ Finset.range l, c ^ i → p = 31 ∨ p = 8191 := by
  sorry

end OMA.S_oeis_a361914
