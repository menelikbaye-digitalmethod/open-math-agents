import Mathlib

/-!
# OEIS A276140

Replacing every mixed pair of integers with the absolute difference of the
integers rebuilds the sequence itself.
-/

namespace OMA.S_oeis_a276140

def a (n : ℕ) : ℕ := [1, 2, 7, 9, 4, 11, 3, 12, 15, 19, 5, 16, 10, 13, 23, 35, 14, 29].getD (n - 1) 0

theorem main : ∀ n : ℕ, a n = [1, 2, 7, 9, 4, 11, 3, 12, 15, 19, 5, 16, 10, 13, 23, 35, 14, 29].getD (n - 1) 0 := by
  sorry

end OMA.S_oeis_a276140
