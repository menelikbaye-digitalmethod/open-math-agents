import Mathlib

open MeasureTheory

namespace OMA.S_mo_252607

/-- Coordinate tail estimates imply a dimension-dependent tail estimate
for the maximum norm by a union bound, with no independence required
between coordinates. In particular any univariate sub-exponential tail
bound B may be inserted on the right. This does not claim a dimension-free
Euclidean-norm Bernstein inequality.

Source: https://mathoverflow.net/questions/252607
Formalization: The finite-dimensional coordinate union bound. -/
theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (d : ℕ) (X : Fin d → Ω → ℝ) (t B : ℝ),
    (∀ i, μ.real {ω | t ≤ |X i ω|} ≤ B) →
    μ.real {ω | ∃ i, t ≤ |X i ω|} ≤ (d:ℝ)*B := by
  sorry

end OMA.S_mo_252607