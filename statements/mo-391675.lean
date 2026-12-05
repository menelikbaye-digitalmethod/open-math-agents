import Mathlib

/-! Source: https://mathoverflow.net/questions/391675 -/

namespace OMA.S_mo_391675

open Set

/-- The closed dual unit ball, viewed with the weak-star topology. -/
def dualBall (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Set (WeakDual ℝ E) :=
  WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1

/-- Separation characterizes weak-star density of representing functionals, and norming characterizes density in the dual unit ball. -/
theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (M : Submodule ℝ (WeakDual ℝ E)),
    (Dense (M : Set (WeakDual ℝ E)) ↔
      ∀ x : E, (∀ f ∈ M, f x = 0) → x = 0) ∧
    (closure ((M : Set (WeakDual ℝ E)) ∩ dualBall E) = dualBall E ↔
      ∀ (x : E) (r : ℝ), r < ‖x‖ →
        ∃ f ∈ (M : Set (WeakDual ℝ E)) ∩ dualBall E, r < f x) := by sorry

end OMA.S_mo_391675
