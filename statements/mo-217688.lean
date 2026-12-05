import Mathlib

/-!
# A Hessian bound for the sigmoid gradient-ascent basin

Source: https://mathoverflow.net/questions/217688
Credit: @marcusbuffett
-/

namespace OMA.S_mo_217688

open scoped BigOperators

open Filter Function Metric Set Topology
open scoped RealInnerProductSpace

/-- The sigmoid objective in the question. -/
noncomputable def objective {m N : ℕ} (σ : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i, 1 / (1 + Real.exp (-(inner ℝ (z i) x) / σ))

/-- A closed ball lies in the basin if the derivative of the gradient
ascent update, computed from the Hessian, has norm uniformly below one there. -/
theorem main : ∀ (m N : ℕ) (σ η : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin m)) (c : EuclideanSpace ℝ (Fin m))
    (r : ℝ) (q : NNReal),
    0 < σ → 0 < η → 0 < r → q < 1 → IsLocalMax (objective σ z) c →
    (∀ y ∈ closedBall c r, DifferentiableAt ℝ (gradient (objective σ z)) y ∧
      ‖ContinuousLinearMap.id ℝ _ + η • fderiv ℝ (gradient (objective σ z)) y‖₊ ≤ q) →
    ∀ x ∈ closedBall c r, Tendsto
      (fun n : ℕ => (fun y => y + η • gradient (objective σ z) y)^[n] x) atTop (𝓝 c) := by
  sorry

end OMA.S_mo_217688
