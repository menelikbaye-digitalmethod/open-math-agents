import Mathlib

/-!
# minimising a sum of lengths with a fixed sum of the free parts

Source: https://mathoverflow.net/questions/342774 (2019).
Credit: @yhay81

Each vector `z_i` (`i = 1, ..., n`) is split into a free part `x_i` (first `k` coordinates)
and a fixed part `y_i` (remaining coordinates). Given the `y_i` and a vector `c`, the question
asks to minimise `∑ i, ‖z_i‖` over the `x_i` subject to `∑ i, x_i = c`, and proposes the
solution `x_i = c * ‖y_i‖ / ∑ j, ‖y_j‖`. The answer on the source page proves this with the
triangle inequality. That claim is stated here: the proposed choice satisfies the constraint,
and its objective value is at most the objective value of every admissible choice.

The free and fixed parts live in Euclidean spaces `EuclideanSpace ℝ (Fin k)` and
`EuclideanSpace ℝ (Fin l)`, and the Euclidean length of `z_i = (x_i, y_i)` is written as
`√(‖x_i‖ ^ 2 + ‖y_i‖ ^ 2)`. The proposed formula needs `∑ j, ‖y_j‖ > 0`, which is assumed.

Not stated here: uniqueness of the minimiser.
-/

namespace OMA.S_mo_342774

/-- The choice `x_i = (‖y_i‖ / ∑ j, ‖y_j‖) • c` meets `∑ i, x_i = c` and minimises
`∑ i, √(‖x_i‖ ^ 2 + ‖y_i‖ ^ 2)` under that constraint. -/
theorem main :
    ∀ (n k l : ℕ) (y : Fin n → EuclideanSpace ℝ (Fin l)) (c : EuclideanSpace ℝ (Fin k)),
      0 < ∑ j, ‖y j‖ →
        (∑ i, (‖y i‖ / ∑ j, ‖y j‖) • c = c) ∧
        ∀ x : Fin n → EuclideanSpace ℝ (Fin k), ∑ i, x i = c →
          ∑ i, √(‖(‖y i‖ / ∑ j, ‖y j‖) • c‖ ^ 2 + ‖y i‖ ^ 2) ≤
            ∑ i, √(‖x i‖ ^ 2 + ‖y i‖ ^ 2) := by
  sorry

end OMA.S_mo_342774
