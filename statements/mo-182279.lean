import Mathlib

open MeasureTheory Filter Topology

namespace OMA.S_mo_182279

theorem main :
    ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace.SeparableSpace V]
      {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
      (L : Ω → V →L[ℝ] ℝ),
      (∀ v : V, ∀ᵐ t ∂μ, L t v = 0) →
      ∀ᵐ t ∂μ, ∀ v : V, L t v = 0 := by
  sorry

end OMA.S_mo_182279
