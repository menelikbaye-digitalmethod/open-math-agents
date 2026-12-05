import Mathlib

/-!
# A266231: Least positive integer x such that x^2 - n = y^3 + z^3 for some positive integers y and z, or 0 if no such x exists.

Source: https://oeis.org/A266231
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A266231 (Zhi-Wei Sun, Dec 24 2015): The conjecture in
A266230 implies that a(n) > 0 for all n > 0.

Conventions:
* The sequence has offset 1 (data 6, 2, 61, 47, 3283, 16, 3, 6, 5, 8, 12, 686, ...).
* a(n) is defined as the least number with a certain property (or 0 if there is none), so the
  assertion that a(n) is positive (exists) is the assertion that a number with the property
  exists; this existence statement is what is formalized.
* The equation x^2 - n = y^3 + z^3 is written without subtraction as x^2 = n + y^3 + z^3, with x,
  y, z positive integers.
-/

namespace OMA.S_oeis_a266231

/-- The conjecture recorded in A266231. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x ^ 2 = n + y ^ 3 + z ^ 3 := by
  sorry

end OMA.S_oeis_a266231
