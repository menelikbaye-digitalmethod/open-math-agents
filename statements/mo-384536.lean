import Mathlib

/-!
# Metric on space of Borel-measurable functions

Source: https://mathoverflow.net/questions/384536
Credit: @marcusbuffett
-/

open MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_384536

def Good {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X]
    (μ : Measure X) (f g : X → Y) (δ : ℝ≥0∞) (K : Set X) : Prop :=
  IsCompact K ∧ ContinuousOn f K ∧ ContinuousOn g K ∧ μ Kᶜ < δ

/-- Interpret the proposed minimizations as infima of positive thresholds.
When the common compact continuity sets have arbitrarily large measure,
the supremum version gives the uniform extended distance and the infimum
version gives the Ky Fan distance. If there is a positive threshold with
no such compact set, the supremum version collapses to zero and the
infimum version is bounded below by that threshold. -/
theorem main :
    ∀ (X Y : Type*) [MetricSpace X] [LocallyCompactSpace X] [MetricSpace Y]
      [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
      (μ : Measure X) [IsProbabilityMeasure μ] (f g : X → Y),
      Measurable f → Measurable g →
      (let D (x : X) := edist (f x) (g x)
       let P := sInf {δ : ℝ≥0∞ | 0 < δ ∧ ∀ K, Good μ f g δ K → ∀ x ∈ K, D x ≤ δ}
       let M := sInf {δ : ℝ≥0∞ | 0 < δ ∧ ∃ K, Good μ f g δ K ∧ ∀ x ∈ K, D x ≤ δ}
       let F := sInf {δ : ℝ≥0∞ | 0 < δ ∧ μ {x | δ < D x} < δ}
       ((∀ δ > 0, ∃ K, Good μ f g δ K) → P = (⨆ x, D x) ∧ M = F) ∧
       (∀ δ > 0, (¬ ∃ K, Good μ f g δ K) → P = 0 ∧ δ ≤ M)) := by
  sorry

end OMA.S_mo_384536
