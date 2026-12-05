import Mathlib

/-!
# OEIS A227405: Order of the symmetry group of the densest possible packing of N circles in a larger circle.

Source: https://oeis.org/A227405

OEIS: "a(14) is unknown but conjectured to be 2."
-/

namespace OMA.S_oeis_a227405

/-- Known and conjectured terms of A227405, offset 2. -/
def a227405 (n : ℕ) : ℕ :=
  [4, 6, 8, 10, 12, 12, 14, 16, 2, 2, 6, 2, 2, 10, 2, 2, 12, 12, 2].getD (n - 2) 0

theorem main : a227405 14 = 2 := by
  sorry

end OMA.S_oeis_a227405
