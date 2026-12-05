import Mathlib

/-! MathOverflow question 264059: https://mathoverflow.net/questions/264059 -/

namespace OMA.S_mo_264059

open MeasureTheory

/-- Expectation for two independent symmetric signs. -/
noncomputable def signMean (f : ℝ × ℝ → ℝ) : ℝ :=
  (f (1,1) + f (1,-1) + f (-1,1) + f (-1,-1)) / 4

noncomputable def dx (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  deriv (fun t => f (t, z.2)) z.1

noncomputable def dy (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  deriv (fun t => f (z.1, t)) z.2

/-- Even for two independent, centered, variance-one signs, no single law
can give the zero-bias integration identity in both coordinates. -/
theorem main : ¬ ∃ μ : Measure (ℝ × ℝ), IsProbabilityMeasure μ ∧
    ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ ⊤ f →
      (Integrable (dx f) μ → signMean (fun z => z.1 * f z) = ∫ z, dx f z ∂μ) ∧
      (Integrable (dy f) μ → signMean (fun z => z.2 * f z) = ∫ z, dy f z ∂μ) := by sorry

end OMA.S_mo_264059
