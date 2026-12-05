import Mathlib

/-!
# Logarithmic moments of the beta distribution at a positive shift

Source: https://mathoverflow.net/questions/159654
Credit: @marcusbuffett
-/

namespace OMA.S_mo_159654

open MeasureTheory ProbabilityTheory

/-- Expand about the upper endpoint. The argument of the resulting
hypergeometric series is `1 / (a+1)`, strictly inside its convergence
disk for every positive shift. -/
theorem main :
    ∀ (α β a : ℝ), 0 < α → 0 < β → 0 < a →
      (∫ x, Real.log (x+a) ∂betaMeasure α β) =
        Real.log (a+1) - ∑' n : ℕ,
          beta α (β + (n : ℝ)+1) / beta α β /
            ((n : ℝ)+1) * (1 / (a+1))^(n+1) := by
  sorry

end OMA.S_mo_159654
