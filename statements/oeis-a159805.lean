import Mathlib

/-!
# A159805: Number of primes p with (2m)^2-(2m-1) <= p < (2m)^2.

Source: https://oeis.org/A159805
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A159805 (Ulrich Krug (leuchtfeuer37(AT)gmx.de), Apr 22
2009): 4) It is conjectured that a(m) >= 1.

Conventions:
* The sequence has offset 1 (data 1, 1, 1, 2, 1, 2, 2, 2, 4, 3, 3, 4, ...).
* `a m` counts the primes in the half-open interval `Finset.Ico`; the subtractions are exact for m
  >= 1. The conjecture is stated for all m >= 1 (the offset).
-/

namespace OMA.S_oeis_a159805

/-- A159805: the number of primes p in the interval of the name. -/
def a (m : ℕ) : ℕ := ((Finset.Ico ((2 * m) ^ 2 - (2 * m - 1)) ((2 * m) ^ 2)).filter Nat.Prime).card

/-- The conjecture recorded in A159805. -/
theorem main : ∀ m : ℕ, 1 ≤ m → 1 ≤ a m := by
  sorry

end OMA.S_oeis_a159805
