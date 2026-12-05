import Mathlib

/-!
# A Gronwall-type bound for a mixed-effect integral inequality

Source: https://mathoverflow.net/questions/379101
Credit: Sudharsan Rajendiran

The asker of MathOverflow question 379101 (2020) considers, for a constant `α ∈ [0, 1]`, a
function `Y` satisfying for all `T ≥ 1`
`Y(T) - (1 / (100 T²)) ∫_1^T (α² + e^{-(T - t)}) Y(t) dt ≲ (α² + e^{-T}) / T² · Y(1)`,
where `a ≲ b` means `a ≤ C b` for an absolute constant `C > 0`, and conjectures the bound
`Y(T) ≲ (α² + e^{-T}) / T² · Y(1)` (for all `T ≥ 1`).

Formalization conventions:
* the implied constants are made explicit: for every constant `C > 0` in the hypothesis there is
  a constant `C' > 0` (depending only on `C`, not on `α`, `Y` or `T`) in the conclusion;
* as is implicit in the Gronwall-type setting of the question, `Y` is assumed nonnegative and
  continuous on `[1, ∞)` (these assumptions are added by us; continuity makes the integral
  meaningful);
* the integral is the interval integral `∫ t in 1..T`.
-/

namespace OMA.S_mo_379101

theorem main :
    ∀ C : ℝ, 0 < C → ∃ C' : ℝ, 0 < C' ∧
      ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      ∀ Y : ℝ → ℝ, ContinuousOn Y (Set.Ici 1) → (∀ t : ℝ, 1 ≤ t → 0 ≤ Y t) →
        (∀ T : ℝ, 1 ≤ T →
          Y T - 1 / (100 * T ^ 2) * (∫ t in (1 : ℝ)..T, (α ^ 2 + Real.exp (-(T - t))) * Y t)
            ≤ C * ((α ^ 2 + Real.exp (-T)) / T ^ 2) * Y 1) →
        ∀ T : ℝ, 1 ≤ T → Y T ≤ C' * ((α ^ 2 + Real.exp (-T)) / T ^ 2) * Y 1 := by
  sorry

end OMA.S_mo_379101
