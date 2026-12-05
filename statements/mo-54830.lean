import Mathlib

namespace OMA.S_mo_54830

open MeasureTheory ProbabilityTheory

/-- The first coordinate is the chosen probability. The remaining coordinates
carry the independent beta laws of its competitors. -/
theorem main : ∀ (n : ℕ) (a b : ℝ) (α β : Fin n → ℝ),
    0 < a → 0 < b → (∀ j, 0 < α j) → (∀ j, 0 < β j) →
    ((betaMeasure a b).prod (Measure.pi fun j => betaMeasure (α j) (β j)))
      {p : ℝ × (Fin n → ℝ) | ∀ j, p.2 j < p.1} =
    ∫⁻ x, (∏ j, (betaMeasure (α j) (β j)) (Set.Iio x)) ∂betaMeasure a b := by
  sorry

end OMA.S_mo_54830
