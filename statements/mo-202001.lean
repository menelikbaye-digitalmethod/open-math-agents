import Mathlib

/-! Source: https://mathoverflow.net/questions/202001 -/

namespace OMA.S_mo_202001

open MeasureTheory
open scoped ENNReal

/-- A nonnegative kernel of row mass at most one and height at most K
has the pointwise Lᵖ bound K^(1/p). Apply this to one row of the heat
kernel with K = C t^(-n/2). The integral of the absolute value bounds
the signed heat semigroup value as well. -/
theorem main :
    ∀ {M : Type} [MeasurableSpace M] (vol : Measure M) (h : M → ℝ≥0∞)
      (f : M → ℝ) (K : ℝ≥0∞) (p : ℝ),
      Measurable h → AEStronglyMeasurable f vol → 1 ≤ p →
      (∀ y, h y ≤ K) → (∫⁻ y, h y ∂vol) ≤ 1 →
      (∫⁻ y, h y * ‖f y‖ₑ ∂vol) ≤ K ^ (1 / p) * eLpNorm' f p vol := by sorry

end OMA.S_mo_202001
