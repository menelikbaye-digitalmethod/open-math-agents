import Mathlib

open MeasureTheory ProbabilityTheory
open Set
open scoped BigOperators

namespace OMA.S_mo_83941

noncomputable def Delta {α : Type*} [MeasurableSpace α]
    (P : ProbabilityTheory.Kernel α α) (f : α → ℝ) (x : α) : ℝ :=
  ∫ y, (f y - f x) ∂(P x)

theorem main :
    ∀ {α : Type*} [MeasurableSpace α]
      (P : ProbabilityTheory.Kernel α α) [ProbabilityTheory.IsMarkovKernel P]
      (π : MeasureTheory.Measure α) [MeasureTheory.IsProbabilityMeasure π]
      (f g : α → ℝ) (A : Set α),
      Measurable f → Measurable g →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C) →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ x, |g x| ≤ C) →
      MeasurableSet A →
      ∫ x in A, Delta P f x * g x ∂π =
        (-(1 / 2 : ℝ)) * ∫ z in A ×ˢ A, (f z.2 - f z.1) * (g z.2 - g z.1) ∂(MeasureTheory.Measure.compProd π P)
        + (1 / 2 : ℝ) * (∫ z in A ×ˢ A, (f z.2 - f z.1) * g z.2 ∂(MeasureTheory.Measure.compProd π P)
            - ∫ z in A ×ˢ A, (f z.2 - f z.1) * g z.2 ∂((MeasureTheory.Measure.compProd π P).map Prod.swap))
        + ∫ z in A ×ˢ Aᶜ, (f z.2 - f z.1) * g z.1 ∂(MeasureTheory.Measure.compProd π P) := by
  sorry

end OMA.S_mo_83941
