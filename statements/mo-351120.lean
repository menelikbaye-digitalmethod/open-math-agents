import Mathlib

/-!
# The solutions of ζ(x) = n are irrational

Source: https://mathoverflow.net/questions/351120
Credit: Sudharsan Rajendiran

For every integer `n ≥ 2` there is a unique real `x_n > 1` with `ζ(x_n) = n` (e.g. `x_2 = 1.72865…`,
`x_3 = 1.41785…`). The asker writes that it is likely that all `x_n` are irrational, but that this is
an open problem, and then studies when a rational solution `ζ(1 + a/b) = n` could exist. We state the
conjectured irrationality: every real `x > 1` with `ζ(x) = n` for an integer `n ≥ 2` is irrational.

Conventions: `ζ` is Mathlib's `riemannZeta`, evaluated at the real point `x` viewed in `ℂ`
(for real `x > 1` this is the usual real series `∑ k⁻ˣ`).
-/

namespace OMA.S_mo_351120

theorem main :
    ∀ n : ℕ, 2 ≤ n → ∀ x : ℝ, 1 < x → riemannZeta (x : ℂ) = (n : ℂ) → Irrational x := by
  sorry

end OMA.S_mo_351120
