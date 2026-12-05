import Mathlib

/-!
# Power functions lie in a cone defined by a differential inequality

Source: https://mathoverflow.net/questions/249509
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question considers the cone of `C²` functions `f : (0, ∞) → (0, ∞)` satisfying
`f(x) ≥ 0` and `f(x) - x f'(x) - x² f''(x) ≥ 0` for all `x > 0`, and observes that every power
function `f(x) = x^p` with `p ∈ [-1, 1]` is in this cone.

Formalized here: exactly this observation. For every real `p` with `-1 ≤ p ≤ 1`, the function
`x ↦ x^p` is `C²` on `(0, ∞)`, takes positive values there, and satisfies the differential inequality
at every `x > 0` (derivatives are `deriv` / `deriv (deriv ·)`).
NOT formalized: the actual question (whether the power functions generate the cone / what its extreme
rays are).
-/

namespace OMA.S_mo_249509

theorem main : ∀ p : ℝ, -1 ≤ p → p ≤ 1 →
    ContDiffOn ℝ 2 (fun x : ℝ => x ^ p) (Set.Ioi 0) ∧
    ∀ x : ℝ, 0 < x →
      0 < x ^ p ∧
      0 ≤ x ^ p - x * deriv (fun y : ℝ => y ^ p) x
            - x ^ 2 * deriv (deriv (fun y : ℝ => y ^ p)) x := by sorry

end OMA.S_mo_249509
