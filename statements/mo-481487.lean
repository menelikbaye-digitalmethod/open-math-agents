import Mathlib

/-!
# Minimizing vertical integral of a Mellin transform

Source: https://mathoverflow.net/questions/481487
Credit: @bry789123-star

The post's EDIT states, for `ε > 0`, the chain
`∫_{-ε-i}^{-ε+i} |ds|/|s| = ∫_{-1/ε}^{1/ε} du/√(u²+1) = 2 log(√(1+1/ε²) + 1/ε) > 2 log(2/ε)`.
The arc-length integral over the vertical segment from `-ε-i` to `-ε+i` is written with the
standard parametrization `s = -ε + i t`, `t ∈ [-1, 1]`, `|ds| = dt`. The post's actual question
(the optimal `η` and the minimal value of the Mellin integral) is not what is stated.
-/

namespace OMA.S_mo_481487

theorem main : ∀ ε : ℝ, 0 < ε →
    (∫ t in (-1 : ℝ)..1, 1 / ‖(-ε : ℂ) + (t : ℂ) * Complex.I‖) =
      (∫ u in (-1 / ε)..(1 / ε), 1 / Real.sqrt (u ^ 2 + 1)) ∧
    (∫ u in (-1 / ε)..(1 / ε), 1 / Real.sqrt (u ^ 2 + 1)) =
      2 * Real.log (Real.sqrt (1 + 1 / ε ^ 2) + 1 / ε) ∧
    2 * Real.log (Real.sqrt (1 + 1 / ε ^ 2) + 1 / ε) > 2 * Real.log (2 / ε) := by
  sorry

end OMA.S_mo_481487
