import Mathlib

/-!
# A159803: Number of primes p with (2m+1)^2 - 2m <= p < (2m+1)^2.

Source: https://oeis.org/A159803
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A159803 (Ulrich Krug (leuchtfeuer37(AT)gmx.de), Apr 22
2009): 4) It is conjectured that a(m) >= 1.

Conventions:
* The sequence has offset 1 (data 1, 1, 2, 2, 1, 3, 2, 3, 4, 4, 3, 5, ...).
* `a m` counts the primes in the half-open interval `Finset.Ico`; the subtractions are exact for m
  >= 1. The conjecture is stated for all m >= 1 (the offset).
-/

namespace OMA.S_oeis_a159803

/-- A159803: the number of primes p in the interval of the name. -/
def a (m : ℕ) : ℕ := ((Finset.Ico ((2 * m + 1) ^ 2 - 2 * m) ((2 * m + 1) ^ 2)).filter Nat.Prime).card

/-- The conjecture recorded in A159803. -/
theorem main : ∀ m : ℕ, 1 ≤ m → 1 ≤ a m := by
  sorry

end OMA.S_oeis_a159803
