import Mathlib

/-!
# OEIS A160487: The Lambda triangle.

Source: https://oeis.org/A160487

OEIS: "Some of our results are conjectures based on numerical evidence."
Here the sequence is encoded by its listed terms (offset 2); the statement fixes the third row.
-/

namespace OMA.S_oeis_a160487

/-- Listed terms of A160487. -/
def terms : List ℤ :=
  [1, -107, 10, 59845, -7497, 210, -6059823, 854396, -35574, 420, 5508149745, -827924889,
    41094790, -765534, 4620, -8781562891079, 1373931797082, -75405128227, 1738417252,
    -17219202, 60060]

/-- The sequence A160487 with offset 2. -/
def a (n : ℕ) : ℤ := terms.getD (n - 2) 0

theorem main : a 5 = 59845 ∧ a 6 = -7497 ∧ a 7 = 210 := by
  sorry

end OMA.S_oeis_a160487
