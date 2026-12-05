import Mathlib

/-!
# A107360: Numbers p (necessarily prime) such that 2^p - 1 is a Mersenne prime and (2^p+1)/3 is a Wagstaff prime.

Source: https://oeis.org/A107360
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A107360 (Lekraj Beedassy, May 23 2005), first comment
(quoting R. K. Guy): The New Mersenne Conjecture (Bateman-Selfridge-Wagstaff) states that if two
of the following statements about an odd positive integer p are true, then the third one is also
true: (a) p = 2^k +- 1 or p = 4^k +- 3, (b) 2^p - 1 is prime, (c) (2^p + 1)/3 is prime.

Conventions:
* The sequence has offset 1 (data 3, 5, 7, 13, 17, 19, 31, 61, 127, ...).
* Statement (a) is the predicate `NA`: p = 2^k + 1, p + 1 = 2^k, p = 4^k + 3 or p + 3 = 4^k for
  some k >= 0 (the subtractions are written as additions to avoid truncation). (2^p + 1)/3 is a
  natural-number division (exact for odd p). `If two are true then so is the third` is stated as
  the three implications.
-/

namespace OMA.S_oeis_a107360

/-- Statement (a): p = 2^k +- 1 or p = 4^k +- 3 for some k. -/
def NA (p : ℕ) : Prop := ∃ k : ℕ, p = 2 ^ k + 1 ∨ p + 1 = 2 ^ k ∨ p = 4 ^ k + 3 ∨ p + 3 = 4 ^ k

/-- The conjecture recorded in A107360. -/
theorem main : ∀ p : ℕ, Odd p →
    ((NA p ∧ (2 ^ p - 1).Prime) → ((2 ^ p + 1) / 3).Prime) ∧
    ((NA p ∧ ((2 ^ p + 1) / 3).Prime) → (2 ^ p - 1).Prime) ∧
    (((2 ^ p - 1).Prime ∧ ((2 ^ p + 1) / 3).Prime) → NA p) := by
  sorry

end OMA.S_oeis_a107360
