import Mathlib

/-! Source: https://mathoverflow.net/questions/24049 -/

namespace OMA.S_mo_24049

open MeasureTheory

/-- Swap symmetry and simultaneous sign symmetry of the joint law give
a sufficient condition for the midpoint weight to maximize the expected
piecewise-quadratic utility. This includes independent draws from a
common symmetric law with finite second moment. -/
theorem main :
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X Y : Ω → ℝ) (swap neg : Ω ≃ᵐ Ω) (β : ℝ),
      MeasurePreserving swap μ μ → MeasurePreserving neg μ μ →
      (∀ w, X (swap w) = Y w ∧ Y (swap w) = X w) →
      (∀ w, X (neg w) = -X w ∧ Y (neg w) = -Y w) →
      1 ≤ β →
      let u : ℝ → ℝ := fun z => if 0 < z then z ^ 2 else -β * z ^ 2
      (∀ a : ℝ, Integrable (fun w => u (a * X w + (1 - a) * Y w)) μ) →
      ∀ a : ℝ, (∫ w, u (a * X w + (1 - a) * Y w) ∂μ) ≤
        ∫ w, u ((1 / 2 : ℝ) * X w + (1 - 1 / 2 : ℝ) * Y w) ∂μ := by sorry

end OMA.S_mo_24049
