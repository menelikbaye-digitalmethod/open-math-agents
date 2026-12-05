import Mathlib

/-! Source: https://mathoverflow.net/questions/101867 -/

namespace OMA.S_mo_101867

open MeasureTheory

/-- Here L a is the nonnegative Lagrangian density along admissible path a.
Normalizing the domain measure only rescales the two actions. If each
minimizer of the ordinary action has constant density almost everywhere,
and the ordinary minimum is attained, the two sets of minimizers coincide. -/
theorem main :
    ∀ {X A : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (L : A → X → ℝ),
      (∀ a, Integrable (L a) μ) →
      (∀ a, Integrable (fun x => L a x ^ 2) μ) →
      (∀ a, ∀ᵐ x ∂μ, 0 ≤ L a x) →
      (∃ a, ∀ b, (∫ x, L a x ∂μ) ≤ ∫ x, L b x ∂μ) →
      (∀ a, (∀ b, (∫ x, L a x ∂μ) ≤ ∫ x, L b x ∂μ) →
        ∃ c, L a =ᵐ[μ] fun _ => c) →
      ∀ a, (∀ b, (∫ x, L a x ∂μ) ≤ ∫ x, L b x ∂μ) ↔
        (∀ b, (∫ x, L a x ^ 2 ∂μ) ≤ ∫ x, L b x ^ 2 ∂μ) := by sorry

end OMA.S_mo_101867
