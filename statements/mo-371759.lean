import Mathlib

/-!
# Almost-sure convergence implies convergence in probability

Source: https://mathoverflow.net/questions/371759
-/
namespace OMA.S_mo_371759

/-- On a probability space, almost-sure (pathwise) convergence of measurable real-valued
random variables implies convergence in probability. -/
theorem main : ∀ {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    [MeasureTheory.IsProbabilityMeasure μ]
    (X : ℕ → α → ℝ) (Xlim : α → ℝ),
    (∀ n, Measurable (X n)) → Measurable Xlim →
    (∀ᵐ a ∂μ, Filter.Tendsto (fun n => X n a) Filter.atTop
      (nhds (Xlim a))) →
    MeasureTheory.TendstoInMeasure μ X Filter.atTop Xlim := by
  sorry

end OMA.S_mo_371759
