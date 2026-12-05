import Mathlib

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_273394

/-- MathOverflow 273394 asks for a shared sufficient condition on the activation
function. Its examples all satisfy `φ (-x) < φ x` for positive `x`. The
integrability hypothesis ensures the stated expectations exist. -/
theorem main :
    ∀ (φ : ℝ → ℝ), (∀ x > 0, φ (-x) < φ x) →
      ∀ β > 0, Integrable (fun x : ℝ => x * φ (β * x)) (gaussianReal 0 1) →
        0 < ∫ x, x * φ (β * x) ∂gaussianReal 0 1 := by
  sorry

end OMA.S_mo_273394
