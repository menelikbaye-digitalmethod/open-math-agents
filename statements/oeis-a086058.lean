import Mathlib

/-!
# OEIS A086058

The sequence lists the decimal digits of the conjectured Masser-Gramain constant.
The entry reports `1.819776 < delta < 1.819833`.
-/

namespace OMA.S_oeis_a086058

/-- Decimal digit `n` of the listed decimal expansion, with offset 1. -/
def a (n : ℕ) : ℕ :=
  [1, 8, 2, 2, 8, 2, 5, 2, 4, 9, 6, 7, 8, 8, 4, 7, 0, 3, 2, 9, 9, 5, 3, 2, 8, 7, 1, 6, 2, 6, 1, 4, 6, 4, 9, 4, 9, 4, 7, 5, 6, 9, 3, 1, 1, 8, 8, 9, 4, 8, 5, 0, 2, 1, 8, 3, 9, 3, 8, 1, 5, 6, 1, 3, 0, 3, 7, 0, 9, 0, 9, 5, 6, 4, 4, 6, 4, 0, 1, 6, 6, 7, 5, 7, 2, 1, 9, 5, 3, 2, 5, 7, 3, 2, 3, 4, 4, 5, 3, 2].getD (n - 1) 0

theorem main : a 1 = 1 ∧ a 2 = 8 ∧ a 3 = 2 ∧ a 4 = 2 ∧ a 5 = 8 ∧ a 6 = 2 ∧ a 7 = 5 ∧ a 8 = 2 := by
  sorry

end OMA.S_oeis_a086058
