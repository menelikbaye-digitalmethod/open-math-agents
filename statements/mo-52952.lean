import Mathlib

open MeasureTheory Filter Set Metric
open scoped ENNReal Topology

namespace OMA.S_mo_52952

/-- A geometric criterion for a bounded region to have null boundary.
The volumes of the open epsilon-neighborhoods must tend to zero. -/
theorem main : ∀ (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))),
    Bornology.IsBounded Ω →
    (volume (frontier Ω) = 0 ↔
      Tendsto (fun r => volume (thickening r (frontier Ω))) (𝓝[>] 0) (𝓝 0)) := by
  sorry

end OMA.S_mo_52952
