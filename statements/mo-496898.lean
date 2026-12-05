import Mathlib

/-!
# A triangular prime pattern in an infinite sumset

Source: https://mathoverflow.net/questions/496898
Author: DimensionalBeing

Strict monotonicity represents the two increasing sequences. The lower
triangle, including the diagonal, must consist of composite numbers.
-/

namespace OMA.S_mo_496898

theorem main :
    ∃ a b : ℕ → ℕ, StrictMono a ∧ StrictMono b ∧
      (∀ i j : ℕ, i < j → Nat.Prime (a i + b j)) ∧
      (∀ i j : ℕ, j ≤ i → 1 < a i + b j ∧ ¬ Nat.Prime (a i + b j)) := by
  sorry

end OMA.S_mo_496898
