import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Convergence Based on Recurrence Relation

Source: https://mathoverflow.net/questions/310754
Credit: @yhay81

The source studies the sequence given by
`X[t] = √(α X[t-1]² + (X[t-1]² - α X[t-2]²) (2 - X[t-1])² / X[t-1]²)` for `t ≥ 2`, with
`X[0] = 0`, `X[1] > 0` and `α ∈ (0, 1)`, and states: "For particular initialization, such that
`∃ k, X_k = 2` it is straightforward to show that the sequence converges to `0`." That claim is
stated here (the recurrence is written for `X (t + 2)`; division is real division).

Not stated here: the source's actual question, convergence of the sequence for every
initialization (to `1`, as its simulations suggest), and its intermediate results.
-/

namespace OMA.S_mo_310754

/-- If some term of the sequence equals `2`, the sequence converges to `0`. -/
theorem main :
    ∀ (α : ℝ) (X : ℕ → ℝ), 0 < α → α < 1 → X 0 = 0 → 0 < X 1 →
      (∀ t, X (t + 2) = Real.sqrt (α * X (t + 1) ^ 2 +
        (X (t + 1) ^ 2 - α * X t ^ 2) * (2 - X (t + 1)) ^ 2 / X (t + 1) ^ 2)) →
      (∃ k, X k = 2) → Filter.Tendsto X Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_310754
