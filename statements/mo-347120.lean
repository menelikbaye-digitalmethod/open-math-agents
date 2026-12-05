import Mathlib

open MeasureTheory Filter
open scoped ENNReal Topology

namespace OMA.S_mo_347120

/-- Conditions on the L¹-valued rows of the kernel that give bounded
continuous, bounded uniformly continuous, or vanishing-at-infinity
outputs. The operator bound is uniform over all bounded inputs. -/
theorem main : ∀ {X : Type} [MetricSpace X] {_ : MeasurableSpace X}
    (μ : Measure X) (K : X → Lp ℝ 1 μ) (M : ℝ), (∀ x, ‖K x‖ ≤ M) →
    ∀ (f : X → ℝ) (C : ℝ), 0 ≤ C → AEStronglyMeasurable f μ →
      (∀ᵐ y ∂μ, ‖f y‖ ≤ C) →
      let T (x : X) := ∫ y, K x y * f y ∂μ
      (∀ x, ‖T x‖ ≤ M * C) ∧
      (Continuous K → Continuous T) ∧
      (UniformContinuous K → UniformContinuous T) ∧
      (Tendsto K (cocompact X) (𝓝 0) → Tendsto T (cocompact X) (𝓝 0)) := by
  sorry

end OMA.S_mo_347120
