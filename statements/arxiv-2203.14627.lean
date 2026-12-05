import Mathlib

/-!
# Equivalent least-squares objectives in Anderson acceleration

Kewang Chen and Cornelis Vuik, *Composite Anderson acceleration method with
dynamic window-sizes and optimized damping*, Section 1, Algorithm 1 and equation (1).
https://arxiv.org/abs/2203.14627

Eliminating the coefficient of the current residual converts the constrained Anderson
least-squares problem to an unconstrained one involving differences of past residuals
from the current residual. The two formulations attain the same objective values,
with the current residual listed first in the constrained formulation.
-/

namespace OMA.S_arxiv_2203_14627

open scoped BigOperators

theorem main : ∀ (m n : ℕ) (r : Fin (m + 1) → EuclideanSpace ℝ (Fin n)),
    {v : ℝ | ∃ a : Fin (m + 1) → ℝ, (∑ i, a i) = 1 ∧
      v = ‖∑ i, a i • r i‖} =
    Set.range (fun w : Fin m → ℝ =>
      ‖r 0 + ∑ i, w i • (r i.succ - r 0)‖) := by
  sorry

end OMA.S_arxiv_2203_14627
