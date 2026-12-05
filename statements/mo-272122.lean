import Mathlib

/-!
# Fractional integral inequality (Hardy-Littlewood-Sobolev)

Source: https://mathoverflow.net/questions/272122
Credit: @marcusbuffett
-/

namespace OMA.S_mo_272122

open scoped BigOperators

open MeasureTheory
open scoped NNReal ENNReal

noncomputable def logPotential (μ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, f y * Real.log |y - x| / |y - x| ^ μ

theorem main : ∀ p q : ℝ, 1 < p → p < q →
    ¬ ∃ C : ℝ≥0, ∀ f : ℝ → ℝ, MemLp f (ENNReal.ofReal p) volume →
      eLpNorm (logPotential (1 + 1 / q - 1 / p) f) (ENNReal.ofReal q) volume ≤
        (C : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume := by
  sorry

end OMA.S_mo_272122
