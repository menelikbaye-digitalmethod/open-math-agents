import Mathlib

/-!
# Stopping time property

Source: https://mathoverflow.net/questions/291092
Credit: @Aryan-Poonacha

The question asks for the displayed conditional-expectation step in the proof of
Theorem 18. Time ranges over the extended nonnegative reals. The stopped value
is integrable, as in the conditional expectation used immediately before the step.
Equality of conditional expectations is almost sure.
-/

namespace OMA.S_mo_291092

open MeasureTheory
open scoped ENNReal

theorem main :
    ∀ {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0∞ m) (X : ℝ≥0∞ → Ω → ℝ)
    (_hm : Martingale X F μ) (_hu : UniformIntegrable X 1 μ)
    (_hc : ∀ᵐ ω ∂μ, ∀ s, ContinuousWithinAt (fun u => X u ω) (Set.Ici s) s)
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime F (fun ω => (T ω : WithTop ℝ≥0∞)))
    (hX : Integrable (fun ω => X (T ω) ω) μ) (t : ℝ≥0∞),
    let Y := fun ω => X (T ω) ω
    let B := {ω | T ω < t}
    let A := {ω | t ≤ T ω}
    (fun ω => B.indicator Y ω + (condExp (hT.min_const t).measurableSpace μ (A.indicator Y)) ω)
      =ᵐ[μ] (fun ω => B.indicator Y ω + A.indicator (condExp (F t) μ Y) ω) := by
  sorry

end OMA.S_mo_291092
