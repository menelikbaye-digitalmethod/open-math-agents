import Mathlib

/-!
# Closedness of the set of probability measures annihilating a measurable function

Source: https://mathoverflow.net/questions/304896
Credit: @marcusbuffett
-/

open MeasureTheory Set

namespace OMA.S_mo_304896

/-- For a bounded Borel function of both signs, closedness of the zero-integral
slice of the weak space of probability measures is equivalent to continuity.
For a function of one sign, it is equivalent to closedness of its zero set. -/
theorem main :
    ∀ (X : Type*) [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
      (f : X → ℝ), Measurable f → (∃ B : ℝ, ∀ x, |f x| ≤ B) →
      (IsClosed {μ : ProbabilityMeasure X | ∫ x, f x ∂(μ : Measure X) = 0} ↔
        Continuous f ∨
          (((∀ x, 0 ≤ f x) ∨ (∀ x, f x ≤ 0)) ∧ IsClosed {x | f x = 0})) := by
  sorry

end OMA.S_mo_304896
