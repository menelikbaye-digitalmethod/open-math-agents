import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace OMA.S_arxiv_2412_11062

open MeasureTheory

/-- A Lebesgue-measurable set is p-large when it has the required mass
in every unit interval with integer endpoints. -/
def IsLargeAtDensity (p : ℝ) (E : Set ℝ) : Prop :=
  NullMeasurableSet E volume ∧
    ∀ k : ℤ, ENNReal.ofReal p ≤ volume (E ∩ Set.Icc (k : ℝ) ((k : ℝ) + 1))

/-- Question 5.5, the universality of the growing powers of two
inside p-large measurable sets for some p below one. -/
theorem main :
    ∃ p : ℝ, 0 ≤ p ∧ p < 1 ∧
      ∀ E : Set ℝ, IsLargeAtDensity p E →
        ∃ x t : ℝ, t ≠ 0 ∧ ∀ n : ℕ, x + t * (2 : ℝ) ^ (n + 1) ∈ E := by
  sorry

end OMA.S_arxiv_2412_11062
