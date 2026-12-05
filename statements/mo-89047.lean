import Mathlib
open MeasureTheory

namespace OMA.S_mo_89047

/-- The second-order delta expansion is exact for `g(x,y)=xy`, even for
non-independent variables: its correction is their covariance. This verifies
a concrete bivariate case of MathOverflow 89047; it does not provide an
asymptotic remainder estimate for general smooth functions.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω → ℝ) (hX : Integrable X μ) (hY : Integrable Y μ) (hXY : Integrable (fun ω => X ω * Y ω) μ),
    (∫ ω, X ω * Y ω ∂μ) = (∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ) +
      ∫ ω, (X ω - ∫ z, X z ∂μ) * (Y ω - ∫ z, Y z ∂μ) ∂μ := by
  sorry

end OMA.S_mo_89047
