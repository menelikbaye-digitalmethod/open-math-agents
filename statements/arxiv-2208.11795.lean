import Mathlib.MeasureTheory.Measure.OpenPos

open MeasureTheory Set

namespace OMA.S_arxiv_2208_11795

-- Lemma 9.4, applied to each realization of the measure with full support.
theorem main :
    ∀ {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
      (μ : Measure X) [μ.IsOpenPosMeasure] (U V : Set X),
    interior (closure U) = U → interior (closure V) = V →
    μ (U \ V) = 0 → μ (V \ U) = 0 → U = V := by sorry

end OMA.S_arxiv_2208_11795
