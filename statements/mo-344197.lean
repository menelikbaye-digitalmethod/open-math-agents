import Mathlib
/-! # Elliptic boundary value problem for vector valued forms
https://mathoverflow.net/questions/344197

Planar unit disk instance, in oriented Cartesian coordinates. A vector-valued
2-form is f dx∧dy, so closedness and the tangential 2-form trace are automatic.
The normal trace of its normal-output part vanishes iff f is orthogonal to the
radius. A vector-valued 1-form has columns A,B. -/
namespace OMA.S_mo_344197
open scoped ContDiff
abbrev E := EuclideanSpace ℝ (Fin 2)
noncomputable def e (i : Fin 2) : E := EuclideanSpace.single i 1
noncomputable def D (i : Fin 2) (f : E → E) (x : E) := fderiv ℝ f x (e i)
theorem main : ∀ A B : E → E, ContDiff ℝ ∞ A → ContDiff ℝ ∞ B →
    (∀ x ∈ Metric.ball (0:E) 1, D 0 A x + D 1 B x = 0) →
    ∃ f : E → E, ContinuousOn f (Metric.closedBall 0 1) ∧ DifferentiableOn ℝ f (Metric.ball 0 1) ∧
      (∀ x ∈ Metric.ball (0:E) 1, D 1 f x = A x ∧ -D 0 f x = B x) ∧
      ∀ x ∈ Metric.sphere (0:E) 1, inner ℝ (f x) x = 0 := by sorry
end OMA.S_mo_344197
