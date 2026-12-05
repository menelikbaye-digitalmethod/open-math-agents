import Mathlib

/-!
# An explicit solution of an integral equation
The question asks for a function `g` on `p > 0` with
`g(p) = 1/p^3 + (2/p^2) * ∫_p^1 (u - p) g(u) du`.
Differentiating twice turns this into the Euler equation `p^2 h'' - 2 h = 2/p` for `h = p^2 g`,
whose solution fitting the boundary data `h(1) = 1`, `h'(1) = -1` is
`g(p) = 7/(9 p^3) + 2/9 - 2 log p / (3 p^3)`.
This file formalizes that this explicit function satisfies the integral equation for every
`p > 0` (it does not address uniqueness of the solution).

Source: https://mathoverflow.net/questions/307560

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_307560

theorem main : ∀ p : ℝ, 0 < p →
    (7 / (9 * p ^ 3) + 2 / 9 - 2 * Real.log p / (3 * p ^ 3)) =
      1 / p ^ 3 + 2 / p ^ 2 * ∫ u in p..1, (u - p) *
        (7 / (9 * u ^ 3) + 2 / 9 - 2 * Real.log u / (3 * u ^ 3)) := by sorry

end OMA.S_mo_307560
