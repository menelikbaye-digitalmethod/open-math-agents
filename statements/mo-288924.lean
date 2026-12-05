import Mathlib

namespace OMA.S_mo_288924

/--
# Convergence of empirical measure in case of proliferation
Source: https://mathoverflow.net/questions/288924

Fixed-initial-population normalization gives mass m/n, not one after growth.
Moreover weak convergence of finite measures (testing all bounded continuous
real functions) forces total masses to converge to the mass of the limit:
a limiting mass other than one rules out a probability limit.
This concerns total mass, not the time derivative of the density at a point.
-/
theorem main :
    (∀ {α : Type} [MeasurableSpace α] (n m : ℕ),
      0 < n → ∀ (x : Fin m → α),
        let μ := (n : ENNReal)⁻¹ • (∑ i : Fin m, MeasureTheory.Measure.dirac (x i))
        μ Set.univ = (m : ENNReal) / n ∧
        (n < m → ¬ MeasureTheory.IsProbabilityMeasure μ)) ∧
    (∀ {α : Type} [MeasurableSpace α] [TopologicalSpace α]
        (μ : ℕ → MeasureTheory.Measure α) (ν : MeasureTheory.Measure α)
        [∀ k, MeasureTheory.IsFiniteMeasure (μ k)]
        [MeasureTheory.IsFiniteMeasure ν] (r : ℝ),
      (∀ f : BoundedContinuousFunction α ℝ,
        Filter.Tendsto (fun k => ∫ x, f x ∂(μ k)) Filter.atTop
          (nhds (∫ x, f x ∂ν))) →
      Filter.Tendsto (fun k => (μ k).real Set.univ) Filter.atTop (nhds r) →
      r ≠ 1 → ¬ MeasureTheory.IsProbabilityMeasure ν) := by
  sorry

end OMA.S_mo_288924
