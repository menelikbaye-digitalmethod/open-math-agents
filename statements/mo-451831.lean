import Mathlib

/-!
# Two-variable inequality with logarithms and cosh (MathOverflow 451831)

Source: https://mathoverflow.net/questions/451831

Credit: @max-otc

The claim: for all p in (0, 1/3] and all real t,
4 * ln(1 - p + p cosh t) * ln((1 + sqrt(1-2p)) / (1 - sqrt(1-2p))) ≤ t^2 * (1 + c p) * sqrt(1-2p),
where c = 2 sqrt 3 * ln(2 + sqrt 3) - 3.
The asker asks whether this is true, so the statement is the inequality as asked.
-/

namespace OMA.S_mo_451831

/-- The constant c = 2 √3 ln(2+√3) - 3. -/
noncomputable def c : ℝ := 2 * Real.sqrt 3 * Real.log (2 + Real.sqrt 3) - 3

theorem main : ∀ p : ℝ, 0 < p → p ≤ 1/3 → ∀ t : ℝ,
    4 * Real.log (1 - p + p * Real.cosh t) *
      Real.log ((1 + Real.sqrt (1 - 2 * p)) / (1 - Real.sqrt (1 - 2 * p)))
      ≤ t ^ 2 * (1 + c * p) * Real.sqrt (1 - 2 * p) := by
  sorry

end OMA.S_mo_451831
