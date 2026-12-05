import Mathlib

namespace OMA.S_mo_152223

abbrev Disk := Metric.closedBall (0 : ℂ) 1
abbrev Cylinder := Metric.sphere (0 : ℂ) 1 × Set.Ioc (0 : ℝ) 1

theorem main : ∀ (X : Type*) [TopologicalSpace X],
    Nonempty (X ≃ₜ Disk) ↔
      CompactSpace X ∧ T2Space X ∧ ∃ p : X, Nonempty ({x : X // x ≠ p} ≃ₜ Cylinder) := by
  sorry

end OMA.S_mo_152223
