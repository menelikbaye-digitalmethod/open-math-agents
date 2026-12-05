import Mathlib

/-! Source: https://mathoverflow.net/questions/297917 -/

open Filter MeasureTheory Metric Set
open scoped Topology

namespace OMA.S_mo_297917

/-- Every non-locally compact metric space has a locally finite Borel measure for
which some Borel set fails the centered Lebesgue–Besicovitch density theorem. -/
theorem main : ∀ (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X],
    ¬ LocallyCompactSpace X →
    ∃ μ : Measure X, IsLocallyFiniteMeasure μ ∧
      ∃ S : Set X, MeasurableSet S ∧ ¬ (∀ᵐ x ∂μ, x ∈ S →
        Tendsto (fun r : ℝ => μ (closedBall x r ∩ S) / μ (closedBall x r))
          (𝓝[>] 0) (𝓝 1)) := by sorry

end OMA.S_mo_297917
