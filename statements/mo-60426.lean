import Mathlib

/-!
# Dimension-independent Lipschitz bounds from cubes to Euclidean balls

Source: https://mathoverflow.net/questions/60426.
Mathlib's norm on a finite product is the sup norm. EuclideanSpace
carries the Euclidean norm. The homeomorphism has a uniform forward
Lipschitz constant, and its inverse is continuous.
-/

namespace OMA.S_mo_60426

abbrev Cube (n : ℕ) :=
  ↥(Metric.closedBall (0 : Fin n → ℝ) 1)

abbrev Ball (n : ℕ) :=
  ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)

theorem main :
    ∃ C : NNReal, ∀ n : ℕ,
      ∃ f : Cube n ≃ₜ Ball n, LipschitzWith C f := by
  sorry

end OMA.S_mo_60426
