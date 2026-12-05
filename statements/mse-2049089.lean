import Mathlib

/-!
# Packing squares of sides 1 through 38 into a square of side 138

Ed Pegg posed the question on Mathematics Stack Exchange on December 8, 2016.
Source: https://math.stackexchange.com/questions/2049089

Formalization for Vol Case. The question uses axis-parallel squares. Coordinates
are real, and shared edges or corners are allowed. Index `i : Fin 38` represents
the square of side `i.val + 1`, with lower-left corner `(x i, y i)`.
-/

namespace OMA.S_mse_2049089

def side (i : Fin 38) : ℝ := (i.val : ℝ) + 1

theorem main :
    ∃ x y : Fin 38 → ℝ,
      (∀ i, 0 ≤ x i ∧ x i + side i ≤ 138 ∧
            0 ≤ y i ∧ y i + side i ≤ 138) ∧
      (∀ i j, i ≠ j →
        x i + side i ≤ x j ∨ x j + side j ≤ x i ∨
        y i + side i ≤ y j ∨ y j + side j ≤ y i) := by
  sorry

end OMA.S_mse_2049089
