import Mathlib

/-!
# A190273: Numbers n such that n' = m+1, with n and m semiprimes and gcd(m,n)>1, where n' is the arithmetic derivative of n.

Source: https://oeis.org/A190273
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A190273 (Giorgio Balzarotti, May 07 2011), Rassias
conjecture quoted in the comment: the Rassias Conjecture (for any prime p there are two primes p1
and p2 such that p*p1=p1+p2+1, p>2, p2>p1).

Conventions:
* The sequence has offset 1 (data 6, 10, 21, 26, 39, 55, 57, 74, 93, 111, 122, 146, ...).
* The conjecture is stated for every prime p > 2 (odd prime); the two primes satisfy p1 < p2 and
  p*p1 = p1 + p2 + 1.
-/

namespace OMA.S_oeis_a190273

/-- The conjecture recorded in A190273. -/
theorem main : ∀ p : ℕ, p.Prime → 2 < p → ∃ p1 p2 : ℕ, p1.Prime ∧ p2.Prime ∧ p1 < p2 ∧ p * p1 =
    p1 + p2 + 1 := by
  sorry

end OMA.S_oeis_a190273
