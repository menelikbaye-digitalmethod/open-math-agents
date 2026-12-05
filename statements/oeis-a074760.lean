import Mathlib

/-!
# OEIS A074760

Decimal expansion of `lambda(1)` in Li's criterion (offset 0).
Conjecture: every listed decimal digit is less than 10.
-/

namespace OMA.S_oeis_a074760

/-- The listed decimal digits of `lambda(1)`. -/
def a (n : ℕ) : ℕ :=
  ([0, 2, 3, 0, 9, 5, 7, 0, 8, 9, 6, 6, 1, 2, 1, 0, 3, 3, 8, 1, 4, 3, 1, 0, 2, 4, 7, 9, 0, 6, 4, 9, 5, 2, 9, 1, 6, 2, 1, 9, 3, 2, 1, 2, 7, 1, 5, 2, 0, 5, 0, 7, 5, 9, 5, 2, 5, 3, 9, 2, 0, 7, 2, 2, 1, 2, 9, 7, 1, 3, 5, 6, 4, 7, 6, 7, 2, 4, 5, 7, 9, 9, 7, 0, 7, 9, 8, 5, 6, 9, 5, 1, 1, 7, 0, 9, 8, 3, 3, 3] : List ℕ)[n]?.getD 0

theorem main : ∀ n : ℕ, a n < 10 := by
  sorry

end OMA.S_oeis_a074760
