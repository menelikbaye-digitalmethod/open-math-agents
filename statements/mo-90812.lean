import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace OMA.S_mo_90812

theorem main :
    ∀ {A : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
      (μ : Measure A) [IsFiniteMeasure μ]
      (g : A → ℝ), Measurable g →
      ∃ κ : Kernel ℝ A, IsMarkovKernel κ ∧
        (∀ᵐ r ∂(Measure.map g μ), κ r {x | g x = r} = 1) ∧
        ∀ f : A → ℝ, Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
          ∫ x, f x ∂μ = ∫ r, (∫ x, f x ∂(κ r)) ∂(Measure.map g μ) := by
  sorry

end OMA.S_mo_90812
