import Mathlib

/-! Source: https://mathoverflow.net/questions/23404 -/

namespace OMA.S_mo_23404

open MeasureTheory Set
open scoped ENNReal

/-- The uniform probability measure on the interval from minus one to one. -/
noncomputable def uniform : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • volume.restrict (Ioc (-1) 1)

/-- Coordinate differences, with the known differences in the left summand. -/
def differences {k m : ℕ} (known : Fin k → ℝ) (target : Fin m → ℝ)
    (u : Fin m → ℝ) : EuclideanSpace ℝ (Fin k ⊕ Fin m) :=
  WithLp.toLp 2 (Sum.elim known (fun i => target i - u i))

/-- Bounds for expected Euclidean distance with any number of uniformly distributed missing coordinates. -/
theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {k m : ℕ} (known : Fin k → ℝ) (target : Fin m → ℝ) (U : Ω → Fin m → ℝ),
    (∀ i, MeasurePreserving (fun w => U w i) μ uniform) →
    ‖differences known target 0‖ ≤ (∫ w, ‖differences known target (U w)‖ ∂μ) ∧
      (∫ w, ‖differences known target (U w)‖ ∂μ) ≤
        Real.sqrt (‖differences known target 0‖ ^ 2 + (m : ℝ) / 3) := by sorry

end OMA.S_mo_23404
