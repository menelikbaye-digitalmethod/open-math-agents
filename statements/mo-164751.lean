import Mathlib

/-! Source: https://mathoverflow.net/questions/164751 -/

namespace OMA.S_mo_164751

open MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ProbabilityTheory

universe u v

/-- For a fixed marginal, reconstructing a joint distribution from a conditional kernel is inverse to conditioning up to almost-everywhere equality. The marginal of the reconstruction is the original measure. -/
theorem main : ∀ (Y : Type u) (X : Type v) [MeasurableSpace Y] [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X]
    (ν : Measure Y) [IsFiniteMeasure ν] (μ : Measure (Y × X)) [IsFiniteMeasure μ]
    (κ : Kernel Y X) [IsMarkovKernel κ],
    (ν ⊗ₘ κ).fst = ν ∧
    (ν ⊗ₘ κ = μ ↔ μ.fst = ν ∧
      condDistrib (Prod.snd : Y × X → X) Prod.fst μ =ᵐ[ν] κ) := by sorry

end OMA.S_mo_164751
