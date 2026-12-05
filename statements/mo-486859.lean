import Mathlib

/-!
# Decreasing expectation of the derivative of the proximal map along Gaussian smoothing

Source: https://mathoverflow.net/questions/486859

Given a positive smooth convex function `h : ℝ → ℝ`, a constant `σ > 0`, and a real random
variable `Y` (with probability law `μY`) independent of `Z ~ N(0, 1)`, this formalizes the
claim that `v ↦ E[Prox'_{v h}(Y + v * σ * Z)]` is nonincreasing on `(0, +∞)`, where
`Prox_{v h}(x) = argmin_{y ∈ ℝ} (h y + (y - x)^2 / (2 * v))`.
-/

namespace OMA.S_mo_486859

open MeasureTheory ProbabilityTheory

/-- The proximal mapping `Prox_{v h}(x) = argmin_{y ∈ ℝ} (h y + (y - x)^2 / (2 * v))`. -/
noncomputable def prox (v : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  Classical.epsilon (fun y : ℝ =>
    IsMinOn (fun t : ℝ => h t + (t - x) ^ 2 / (2 * v)) Set.univ y)

theorem main :
    ∀ (h : ℝ → ℝ), (∀ y : ℝ, 0 < h y) → ContDiff ℝ (⊤ : ℕ∞) h → ConvexOn ℝ Set.univ h →
      ∀ (σ : ℝ), 0 < σ → ∀ (μY : Measure ℝ) [IsProbabilityMeasure μY],
        AntitoneOn
          (fun v : ℝ => ∫ p : ℝ × ℝ, deriv (prox v h) (p.1 + v * σ * p.2)
            ∂(μY.prod (gaussianReal 0 1)))
          (Set.Ioi 0) := by
  sorry

end OMA.S_mo_486859
