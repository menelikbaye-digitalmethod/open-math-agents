import Mathlib

/-!
# A266153: Least positive integer y such that -n = x^4 - y^3 + z^2 for some positive integers x and z, or 0 if no such y exists.

Source: https://oeis.org/A266153
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A266153 (Zhi-Wei Sun, Dec 22 2015): The conjecture in
A266152 implies that a(n) > 0 for all n > 0.

Conventions:
* The sequence has offset 1 (data 3, 3, 2, 6, 13, 2, 3, 5, 5, 3, 28, 4, ...).
* a(n) is defined as the least number with a certain property (or 0 if there is none), so the
  assertion that a(n) is positive (exists) is the assertion that a number with the property
  exists; this existence statement is what is formalized.
* The equation -n = x^4 - y^3 + z^2 is written without subtraction as y^3 = x^4 + z^2 + n, with x,
  y, z positive integers.
-/

namespace OMA.S_oeis_a266153

/-- The conjecture recorded in A266153. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ y ^ 3 = x ^ 4 + z ^ 2 + n := by
  sorry

end OMA.S_oeis_a266153
