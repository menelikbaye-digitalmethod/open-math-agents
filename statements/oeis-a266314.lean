import Mathlib

/-!
# A266314: Least positive integer x such that n + x^7 = y^2 + z^2 for some positive integers y and z, or 0 if no such x exists.

Source: https://oeis.org/A266314
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A266314 (Zhi-Wei Sun, Dec 27 2015): The general
conjecture in A266277 implies that for each odd prime p and any integer m there are positive
integers x, y and z such that m + x^p = y^2 + z^2.

Conventions:
* The sequence has offset 0 (data 2, 1, 2, 13, 1, 3, 7, 1, 2, 1, 3, 15, ...).
* m, x, y, z are integers (`ℤ`), with x, y, z positive.
* The terms a(n) of the sequence are the least such x for p = 7 and m = n >= 0.
-/

namespace OMA.S_oeis_a266314

/-- The conjecture recorded in A266314. -/
theorem main : ∀ p : ℕ, p.Prime → Odd p → ∀ m : ℤ, ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    m + x ^ p = y ^ 2 + z ^ 2 := by
  sorry

end OMA.S_oeis_a266314
