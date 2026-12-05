import Mathlib

open MeasureTheory Set

namespace OMA.S_mo_72473

noncomputable def balance {X : Type} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (c a : ℝ) : ℝ :=
  ∫ x, (max (f x - a) 0 - c * max (a - f x) 0) ∂μ

noncomputable def weight {X : Type} (c : ℝ) (s : Set X) (x : X) : ℝ := by
  classical
  exact if x ∈ s then c else 1

noncomputable def weightedMean {X : Type} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (c : ℝ) (s : Set X) : ℝ :=
  (∫ x, weight c s x * f x ∂μ) / (∫ x, weight c s x ∂μ)

/-- There is a unique value at which the area above equals c times the area
below. It is the least or greatest weighted mean over measurable partitions,
according to which side is weighted more. For a finite uniform distribution
this gives an exact formula using finitely many weighted averages. -/
theorem main :
    ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (f : X → ℝ) (c : ℝ), Measurable f → Integrable f μ → 0 < c →
      (∃! a, balance μ f c a = 0) ∧
      ∀ a, balance μ f c a = 0 →
        (1 ≤ c → IsLeast (weightedMean μ f c '' {s | MeasurableSet s}) a) ∧
        (c ≤ 1 → IsGreatest (weightedMean μ f c '' {s | MeasurableSet s}) a) := by
  sorry

end OMA.S_mo_72473
