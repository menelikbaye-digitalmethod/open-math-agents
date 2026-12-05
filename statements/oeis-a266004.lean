import Mathlib

/-!
# A266004: Least nonnegative integer y such that -n = x^4 - y^3 + z^2 for some nonnegative integers x and z, or -1 if no such y exists.

Source: https://oeis.org/A266004
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A266004 (Zhi-Wei Sun, Dec 19 2015): The conjecture in
A266003 implies that a(n) > 0 for all n > 0.

Conventions:
* The sequence has offset 1 (data 1, 3, 2, 2, 13, 2, 2, 2, 5, 3, 3, 4, ...).
* a(n) is the least nonnegative integer y such that -n = x^4 - y^3 + z^2 for some nonnegative
  integers x and z, or -1 if there is none; for n > 0 the value y = 0 is impossible, so a(n) > 0
  says that such x, y, z exist. The equation is written without subtraction as y^3 = x^4 + z^2 +
  n.
-/

namespace OMA.S_oeis_a266004

/-- The conjecture recorded in A266004. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ x y z : ℕ, y ^ 3 = x ^ 4 + z ^ 2 + n := by
  sorry

end OMA.S_oeis_a266004
