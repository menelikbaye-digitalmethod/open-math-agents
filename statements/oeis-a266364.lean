import Mathlib

/-!
# OEIS A266364: m + x^2 = y^3 + z^4 is solvable in positive integers for every integer m

Source: https://oeis.org/A266364
Credit: Sudharsan Rajendiran

A266364(n) (Zhi-Wei Sun, Dec 28 2015) is the least positive integer `x` such that
`n + x^4 = y^2 + z^3` for some positive integers `y` and `z`, or 0 if no such `x` exists. The
entry comments that the general conjecture in A266277 implies that for any integer `m` there are
positive integers `x`, `y` and `z` such that `m + x^2 = y^3 + z^4`; we state this claim.

Conventions: `m` ranges over `ℤ` and `x, y, z` over positive natural numbers, cast to `ℤ`.
-/

namespace OMA.S_oeis_a266364

theorem main : ∀ m : ℤ, ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    m + (x : ℤ) ^ 2 = (y : ℤ) ^ 3 + (z : ℤ) ^ 4 := by
  sorry

end OMA.S_oeis_a266364
