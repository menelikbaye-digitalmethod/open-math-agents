import Mathlib

/-!
# Countable affinity need not imply the barycenter identity

Source: https://mathoverflow.net/questions/176635
-/

open MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_176635

/-- A bounded measurable functional can preserve every countable probability
mixture and still fail the identity for a general law of probability measures. -/
theorem main :
    ∃ f : ProbabilityMeasure ℝ → ℝ,
      Measurable f ∧ (∀ p, f p ∈ Icc 0 1) ∧
      (∀ (w : ℕ → ℝ≥0∞) (p : ℕ → ProbabilityMeasure ℝ) (q : ProbabilityMeasure ℝ),
        (∑' n, w n) = 1 →
        q.toMeasure = Measure.sum (fun n => w n • (p n).toMeasure) →
        f q = ∑' n, (w n).toReal * f (p n)) ∧
      ∃ (ν : ProbabilityMeasure (ProbabilityMeasure ℝ)) (q : ProbabilityMeasure ℝ),
        ν.toMeasure.bind ProbabilityMeasure.toMeasure = q.toMeasure ∧
        f q ≠ ∫ p, f p ∂ν.toMeasure := by
  sorry

end OMA.S_mo_176635
