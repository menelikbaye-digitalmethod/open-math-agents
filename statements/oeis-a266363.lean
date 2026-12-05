import Mathlib

/-!
# A266363: Least positive integer x such that n + x^2 = y^3 + z^4 for some positive integers y and z, or 0 if no such x exists.

Source: https://oeis.org/A266363
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A266363 (Zhi-Wei Sun, Dec 28 2015): The general
conjecture in A266277 implies that for any integer m there are positive integers x, y and z such
that m + x^2 = y^3 + z^4.

Conventions:
* The sequence has offset 0 (data 3, 1, 302, 5, 47, 2, 362, 6, 1, 372, 14, 61, ...).
* m, x, y, z are integers (`ℤ`), with x, y, z positive.
* The terms a(n) of the sequence are the least such x for m = n >= 0.
-/

namespace OMA.S_oeis_a266363

/-- The conjecture recorded in A266363. -/
theorem main : ∀ m : ℤ, ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ m + x ^ 2 = y ^ 3 + z ^ 4 := by
  sorry

end OMA.S_oeis_a266363
