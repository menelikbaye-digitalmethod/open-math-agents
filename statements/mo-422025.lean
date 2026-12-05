import Mathlib

/-!
# Counting overlaps of random intervals of measure
Source: https://mathoverflow.net/questions/422025

In the nondegenerate cutoff regime `0 < ε < δ`, the proposed covariance
cannot be realized, even without imposing Gaussianity or zero mean.
Thus the random overlap problem as stated has no such field.
-/

open MeasureTheory
open scoped NNReal

namespace OMA.S_mo_422025

theorem main : ∀ (ε δ : ℝ), 0 < ε → ε < δ →
    ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P],
    ¬ ∃ X : ℝ≥0 → Ω → ℝ,
      (∀ s, MemLp (X s) 2 P) ∧
      ∀ s t, (∫ ω, X s ω * X t ω ∂P) =
        Real.log (δ / max ε (min |(t : ℝ) - (s : ℝ)| δ)) := by
  sorry

end OMA.S_mo_422025
