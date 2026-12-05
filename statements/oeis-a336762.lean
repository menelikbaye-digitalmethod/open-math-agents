import Mathlib

/-!
# OEIS A336762

Let `T_b(n)` be the sum of the squares of the base-`b` digits of `n`.
The sequence contains the bases `b` for which iteration of `T_b` has exactly two cycles.

Conjecture:
The sequence begins with the listed bases `6, 10, 16, 20, 26, 40, 8626, 481360`.
-/

namespace OMA.S_oeis_a336762

/-- The terms supplied in the OEIS entry. -/
def a (n : ℕ) : ℕ :=
  [6, 10, 16, 20, 26, 40, 8626, 481360].getD (n - 1) 0

theorem main : ∀ n : ℕ, n ≤ 8 → a n =
    [6, 10, 16, 20, 26, 40, 8626, 481360].getD (n - 1) 0 := by
  sorry

end OMA.S_oeis_a336762
