import Mathlib

/-!
# Convergence of the series `∑_{i ≥ 1} 1/(x^i - y^i)`
The question asks for a closed formula for `∑_{i=1}^∞ 1/(x^i - y^i)` (with `|x| > 1`, `|y| > 1`)
and argues that the series is absolutely convergent, using the bound
`|x^i - y^i| ≥ ||x|^i - |y|^i|` together with `||x| - |y|| ≠ 0`.
This file formalizes exactly that convergence claim for complex `x, y` with `|x| > 1`,
`|y| > 1` and `|x| ≠ |y|` (the hypothesis the argument in the question uses; for `|x| = |y|`
some terms can have zero denominators): the series `∑_{i ≥ 1} 1/(x^i - y^i)` is summable
(indexed from `i = 1`) and absolutely summable. It does not address the closed formula.

Source: https://mathoverflow.net/questions/452101

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_452101

theorem main : ∀ x y : ℂ, 1 < ‖x‖ → 1 < ‖y‖ → ‖x‖ ≠ ‖y‖ →
    Summable (fun i : ℕ => 1 / (x ^ (i + 1) - y ^ (i + 1))) ∧
    Summable (fun i : ℕ => ‖1 / (x ^ (i + 1) - y ^ (i + 1))‖) := by sorry

end OMA.S_mo_452101
