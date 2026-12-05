import Mathlib

/-! Source: https://mathoverflow.net/questions/282661 -/

namespace OMA.S_mo_282661

open MeasureTheory

/-- The time-one update for the specified cubic ODE. Moment bounds on the
noise alone do not ensure uniqueness. Arbitrarily small nonzero constant
increments give i.i.d. noise with every exponential moment and at least two
stationary probability measures. -/
theorem main :
    ∃ y : ℝ → ℝ → ℝ,
      (∀ x, y x 0 = x) ∧
      (∀ x t, 0 ≤ t → HasDerivAt (y x) (y x t - (y x t)^3) t) ∧
      ∀ ε > (0 : ℝ), ∃ c : ℝ, 0 < c ∧ c < ε ∧
        ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≠ ν ∧
          μ.map (fun x => y x 1 + c) = μ ∧ ν.map (fun x => y x 1 + c) = ν := by sorry

end OMA.S_mo_282661
