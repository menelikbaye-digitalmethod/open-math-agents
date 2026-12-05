import Mathlib

/-!
# A266528: Least positive integer x such that n + x^5 = y^2 + z^3 for some positive integers y and z, or 0 if no such x exists.

Source: https://oeis.org/A266528
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A266528 (Zhi-Wei Sun, Dec 31 2015): By the general
conjecture in A266277, for any integer m there are positive integers x, y and z such that m + x^5
= y^2 + z^3.

Conventions:
* The sequence has offset 0 (data 8, 1, 8, 3, 1, 2, 11, 5, 1, 1, 42, 1, ...).
* m, x, y, z are integers (`ℤ`), with x, y, z positive.
* The terms a(n) of the sequence are the least such x for m = n >= 0.
-/

namespace OMA.S_oeis_a266528

/-- The conjecture recorded in A266528. -/
theorem main : ∀ m : ℤ, ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ m + x ^ 5 = y ^ 2 + z ^ 3 := by
  sorry

end OMA.S_oeis_a266528
