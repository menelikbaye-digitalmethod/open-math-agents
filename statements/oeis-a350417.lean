import Mathlib

/-!
# OEIS A350417

The maximum number of rows of width `n` obtainable by stacking distinct squares
of sizes from `1` through `n`, with no voids or overhangs. The listed terms are
conjectured from drawings.
-/

namespace OMA.S_oeis_a350417

/-- The listed initial values of the maximum row count for squares of sizes up to `n`. -/
def a (n : ℕ) : ℕ :=
  [0, 1, 2, 4, 5, 7, 8, 12, 12, 16, 15, 20, 24, 26, 25, 30, 29, 35, 33, 40,
   40, 47, 46, 61, 51, 73, 56, 63, 61, 71, 71, 82, 82, 90, 83, 96, 95, 108,
   99, 108, 111, 127, 102, 146, 144, 130, 150, 150, 161, 144, 160, 175, 173,
   186, 162, 183, 179, 200, 182, 202, 197, 226][n]!

theorem main : a 1 = 1 ∧ a 2 = 2 ∧ a 3 = 4 ∧ a 4 = 5 ∧ a 5 = 7 := by
  sorry

end OMA.S_oeis_a350417
