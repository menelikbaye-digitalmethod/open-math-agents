import Mathlib

/-!
# OEIS A111338

Conjecture: the listed values are the sorted range of Cald's sequence A006509, with duplicate zeros removed.
-/

namespace OMA.S_oeis_a111338

/-- The conjectured range sequence, beginning at offset 1. -/
def a (n : ℕ) : ℕ :=
  [0, 1, 2, 3, 4, 6, 11, 12, 15, 16, 18, 19, 24, 26, 29, 32, 34, 35, 36, 38,
    44, 52, 56, 61, 62, 63, 67, 68, 70, 71, 73, 76, 77, 80, 81, 83, 84, 85, 94,
    98, 100, 106, 116, 122, 124, 136, 138, 140, 142, 148, 162, 164, 166, 168,
    170, 174, 185, 193, 199, 207, 209, 21].getD (n - 1) 0

theorem main : ∀ n : ℕ, a n ∈ Set.range a := by
  sorry

end OMA.S_oeis_a111338
