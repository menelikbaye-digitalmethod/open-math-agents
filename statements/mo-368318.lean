import Mathlib

open Filter MeasureTheory
open scoped ENNReal Topology

namespace OMA.S_mo_368318

/-- Strong L² convergence of both factors implies convergence of the
weighted product integral for an essentially bounded weight. For a bounded
space-time domain the continuous weights in the question satisfy this
hypothesis by compactness of the closure. The second part shows the
need for a restriction on the weight or domain: even for smooth sequences
converging strongly in the spatial H¹ norm, a continuous unbounded weight
can keep the product integral away from zero. The functions are constant
in time on the unit time interval. -/
theorem main : (∀ {X : Type} [MeasurableSpace X] (μ : Measure X) (w : X → ℝ),
    AEStronglyMeasurable w μ →
    (∃ C : ℝ, ∀ᵐ x ∂μ, ‖w x‖ ≤ C) →
    ∀ (u v : ℕ → Lp ℝ 2 μ) (u₀ v₀ : Lp ℝ 2 μ),
      Tendsto u atTop (𝓝 u₀) → Tendsto v atTop (𝓝 v₀) →
      Tendsto (fun n => ∫ x, v n x * w x * u n x ∂μ) atTop
        (𝓝 (∫ x, v₀ x * w x * u₀ x ∂μ))) ∧
    (∃ u : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ ⊤ (u n)) ∧
      (∀ n, Integrable (fun x => (u n x)^2) ∧
        Integrable (fun x => (deriv (u n) x)^2) ∧
        Integrable (fun x => Real.exp x * (u n x)^2)) ∧
      Tendsto (fun n => ∫ x, (u n x)^2) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ x, (deriv (u n) x)^2) atTop (𝓝 0) ∧
      ∃ c > 0, ∀ n, (∫ _t : ℝ in Set.Icc 0 1, ∫ x, Real.exp x * (u n x)^2) = c) := by
  sorry

end OMA.S_mo_368318
