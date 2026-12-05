import Mathlib

/-!
# Nonattainment of the graph supremum minimization problem

Source: https://mathoverflow.net/questions/279578

The witnessing probability measure is supported on x₁ = 0. On this line,
the graph supremum is nonnegative since the term with y₁ = 0 is zero.
The cost is therefore expressed as a nonnegative extended integral.
-/

open MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_279578

noncomputable def cost (ν : Measure (ℝ × ℝ)) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ⨆ y : ℝ, ENNReal.ofReal (x.1 * f y + x.2 * y - y * f y) ∂ν

theorem main :
    ∃ ν : Measure (ℝ × ℝ), IsProbabilityMeasure ν ∧ ν {x | x.1 = 0} = 1 ∧
      ¬ ∃ f : ℝ → ℝ, Measurable f ∧
        ∀ g : ℝ → ℝ, Measurable g → cost ν f ≤ cost ν g := by sorry

end OMA.S_mo_279578
