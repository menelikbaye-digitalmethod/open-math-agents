import Mathlib

/-!
# OEIS A296343

Numbers in cells in spiral A274820 on the spoke through the center with slope 0 degrees.
It is conjectured that this sequence and A296346 together are a permutation of the nonnegative numbers.
-/

namespace OMA.S_oeis_a296343

def a (n : ℕ) : ℕ :=
  [0, 1, 3, 7, 6, 8, 12, 16, 14, 17, 21, 22, 20, 24, 29, 25, 41, 30, 36, 34,
   37, 38, 45, 43, 56, 44, 51, 48, 52, 54, 55, 70, 57, 61, 63, 66, 83, 85, 69,
   92, 74, 82, 77, 104, 86, 106, 79, 87, 117, 118, 93, 94, 96, 97, 98, 99, 103,
   102, 110, 112, 111, 113, 116, 154].getD n 0

theorem main : ∀ n : ℕ, a n ∈ Set.range a := by
  sorry

end OMA.S_oeis_a296343
