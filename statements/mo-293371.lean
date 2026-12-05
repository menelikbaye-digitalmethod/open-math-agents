import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.Basic

/-!
# Particular dynamical system having a bounded orbit

Source: https://mathoverflow.net/questions/293371
Credit: @yhay81

The question takes `f(x) = √x` for `x ≥ 2` and `f(x) = x / (2 - x)` for `x < 2`, the starting
point `x₀ = (1 + √5)/2`, and asks whether the orbit `xₙ = f^[n](x₀)` is bounded or dense.
In a comment, a numerical computation ("the adjusted result") lists the orbit as
`4.236, 2.058, 1.435, 2.538, 1.593, 3.914, 1.978, 91.01, 9.540, 3.089, -2.837, -0.587, …`,
negative from `x₁₁` on and tending to `0`.

That computed orbit is wrong. Stated here: every term `xₙ` with `n ≥ 1` is at least `√2`
(the interval `[√2, ∞)` is mapped into itself and contains `x₁ = 2 + √5`). Consequently
`x₁₁` is not negative and the orbit does not tend to `0`; these two consequences are stated
as well (with `x 11 = f^[11] x₀`, the comment's eleventh listed term, its list starting at
`x₁`).

Not stated here: the question itself (whether the orbit is bounded or dense), and another
comment's heuristic about an invariant ergodic measure on `[√2, ∞)`.
-/

namespace OMA.S_mo_293371

open Filter Topology

/-- The map of the question. -/
noncomputable def f (x : ℝ) : ℝ := if 2 ≤ x then Real.sqrt x else x / (2 - x)

/-- The orbit `xₙ = f^[n](x₀)` with `x₀ = (1 + √5)/2`. -/
noncomputable def x (n : ℕ) : ℝ := f^[n] ((1 + Real.sqrt 5) / 2)

theorem main :
    (∀ n : ℕ, 1 ≤ n → Real.sqrt 2 ≤ x n) ∧ ¬ x 11 < 0 ∧ ¬ Tendsto x atTop (𝓝 0) := by
  sorry

end OMA.S_mo_293371
