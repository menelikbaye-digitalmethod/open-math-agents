import Mathlib

namespace OMA.S_mo_225832

open Pointwise

/-- MathOverflow 225832, "Derivatives of Minkowski function?"
https://mathoverflow.net/questions/225832

For `A ⊆ ℝⁿ` let `M = conv(A)` and let `f(x) = inf {t ≥ 0 : x ∈ t M}` be the Minkowski function
of `M`. The asker wonders whether `f` has a gradient with respect to `x`; we state the claim that
it is differentiable at every point `x ∈ ℝⁿ` (for every `n ≥ 1` and every `A`). -/
theorem main : ∀ (n : ℕ), 1 ≤ n → ∀ (A : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)),
    DifferentiableAt ℝ (fun y => sInf {t : ℝ | 0 ≤ t ∧ y ∈ t • convexHull ℝ A}) x := by
  sorry

end OMA.S_mo_225832
