import Mathlib

/-!
# OEIS A143105

The sequence consists of odd `d` for which the polynomial overlap and positivity conditions in the entry hold.

Conjecture: It is unknown whether this sequence is infinite. A143106 is definitely a subsequence, but equality is unknown.
-/

namespace OMA.S_oeis_a143105

/-- The listed terms of OEIS A143105. -/
def a (n : ℕ) : ℕ :=
  [1, 3, 5, 9, 17, 21, 33, 41, 45, 53, 69, 77, 81, 93, 105, 113, 117, 125, 129,
   141, 149, 153, 161, 165, 177, 185, 201, 213, 221, 225, 249, 261, 269, 273,
   285, 297, 305, 309, 333, 341, 345, 357, 365, 369, 381, 405, 413, 417, 429,
   437, 441, 453, 465, 473, 48].getD n 0

theorem main : ∀ n : ℕ, n < 54 → a n % 2 = 1 := by
  sorry

end OMA.S_oeis_a143105
