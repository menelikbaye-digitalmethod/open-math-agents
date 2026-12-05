import Mathlib

namespace OMA.S_mo_182955

open MeasureTheory ProbabilityTheory
open scoped ENNReal

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Integrate each center over the area left by all preceding centers. -/
noncomputable def insertion (μ : Measure Plane) (r : ℝ) : ℕ → Set Plane → ℝ≥0∞
  | 0, _ => 1
  | k+1, D => ∫⁻ x in D, insertion μ r k (D \ Metric.ball x (2*r)) ∂μ

theorem main : ∀ (S : Set Plane), MeasurableSet S → volume S ≠ 0 → volume S ≠ ∞ →
    ∀ (k : ℕ) (r : ℝ), 0 ≤ r →
      let μ := ProbabilityTheory.cond volume S
      (Measure.pi fun _ : Fin k => μ)
          {x : Fin k → Plane | ∀ i j, i < j → 2*r ≤ dist (x i) (x j)} =
        insertion μ r k Set.univ := by
  sorry

end OMA.S_mo_182955
