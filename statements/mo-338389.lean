import Mathlib

namespace OMA.S_mo_338389

open MeasureTheory

noncomputable def transform {X Y : Type*} [MeasurableSpace X] (μ : Measure X)
    (K : Y → X → ℂ) (g : X → ℂ) (y : Y) : ℂ := ∫ x, K y x * g x ∂μ

/-- An integral kernel representing an inverse is never unique pointwise with a null singleton. With integrable rows, testing indicator functions determines each row almost everywhere. With a measure positive on nonempty open sets, continuous rows are then uniquely determined pointwise. -/
theorem main :
    ∀ (X Y : Type*) [Nonempty X] [Nonempty Y] [TopologicalSpace X] [MeasurableSpace X]
      (μ : Measure X) [NullSingletonClass μ] [μ.IsOpenPosMeasure],
      (∀ K : Y → X → ℂ, ∃ L ≠ K, ∀ g, transform μ K g = transform μ L g) ∧
      ∀ K L : Y → X → ℂ, (∀ y, Integrable (K y) μ) → (∀ y, Integrable (L y) μ) →
        (∀ s : Set X, MeasurableSet s → μ s < ⊤ →
          transform μ K (s.indicator fun _ => 1) = transform μ L (s.indicator fun _ => 1)) →
        (∀ y, K y =ᵐ[μ] L y) ∧ ((∀ y, Continuous (K y)) → (∀ y, Continuous (L y)) → K = L) := by sorry

end OMA.S_mo_338389
