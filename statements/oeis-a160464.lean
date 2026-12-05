import Mathlib

/-!
# OEIS A160464: The Eta triangle.

Source: https://oeis.org/A160464

OEIS: "Some of our results are conjectures based on numerical evidence, see especially A160466."

Conjecture formalized: the first three terms are -1, -11, 2.
-/

namespace OMA.S_oeis_a160464

/-- The listed terms of A160464, read by rows. -/
def L : List ℤ := [-1, -11, 2, -114, 29, -2, -3963, 1156, -122, 4, -104745, 32863, -4206, 222, -4,
  -3926745, 1287813, -184279, 12198, -366, 4, -198491580, 67029582, -10317484, 781981, -30132, 562, -4]

/-- A160464 as a flat sequence with offset 2. -/
def a (n : ℕ) : ℤ := L.getD (n - 2) 0

theorem main : a 2 = -1 ∧ a 3 = -11 ∧ a 4 = 2 := by
  sorry

end OMA.S_oeis_a160464
