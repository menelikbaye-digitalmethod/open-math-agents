import Mathlib

/-!
# A266985: Least positive integer x such that n + x^3 = y^2 + z^5 for some positive integers y and z, or 0 if no such x exists.

Source: https://oeis.org/A266985
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A266985 (Zhi-Wei Sun, Jan 08 2016): The general
conjecture in A266277 implies that for any integer m there are positive integers x, y and z with m
+ x^3 = y^2 + z^5.

Conventions:
* The sequence has offset 0 (data 7, 1, 2, 34, 1, 55, 3, 5, 30, 1, 3, 242, ...).
* m, x, y, z are integers (`ℤ`), with x, y, z positive.
* The terms a(n) of the sequence are the least such x for m = n >= 0.
-/

namespace OMA.S_oeis_a266985

/-- The conjecture recorded in A266985. -/
theorem main : ∀ m : ℤ, ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ m + x ^ 3 = y ^ 2 + z ^ 5 := by
  sorry

end OMA.S_oeis_a266985
