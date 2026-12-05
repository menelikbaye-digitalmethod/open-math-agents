import Mathlib

/-!
# A190274: Numbers n such that n' = p^2-1, with n = semiprime = p*q, n' is the arithmetic derivative of n. Also: semiprimes of the form p*(p^2-p-1).

Source: https://oeis.org/A190274
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A190274 (Giorgio Balzarotti, May 07 2011), Rassias
conjecture quoted in the comment: the Rassias Conjecture (for any prime p there are two primes p1
and p2 such that p*p1=p1+p2+1, p>2, p2>p1)

Conventions:
* The sequence has offset 1 (data 15, 95, 287, 1199, 4607, 23519, 28799, 101567, 223199, 296207,
  352799, 903167, ...).
* The conjecture is stated for every prime p > 2 (odd prime); the two primes satisfy p1 < p2 and
  p*p1 = p1 + p2 + 1.
-/

namespace OMA.S_oeis_a190274

/-- The conjecture recorded in A190274. -/
theorem main : ∀ p : ℕ, p.Prime → 2 < p → ∃ p1 p2 : ℕ, p1.Prime ∧ p2.Prime ∧ p1 < p2 ∧ p * p1 =
    p1 + p2 + 1 := by
  sorry

end OMA.S_oeis_a190274
