import Mathlib

/-!
# An integral inequality with a Gaussian kernel (MathOverflow 146805)

Source: https://mathoverflow.net/questions/146805
Credit: Sudharsan Rajendiran

Let `g : ℝ → ℝ` be bounded with derivative `g'`. The asker has shown that for all `w ∈ ℝ`,
`|w ∫_0^1 ∫_ℝ t g'(tw + x √(1 - t²)) e^(-x²/2) dx dt| ≤ 8 √π ‖g‖_∞`,
and asks to prove the extension: for every positive integer `n` and all `w ∈ ℝ`,
`|w ∫_0^1 ∫_ℝ t^n g'(tw + x √(1 - t²)) e^(-x²/2) dx dt| ≤ 8 √π ‖g‖_∞`.
This extension is the statement below.

Formalization: `g` is differentiable everywhere and `g'` is `deriv g`; the sup norm is
replaced by an arbitrary bound `M` with `|g x| ≤ M` for all `x` (equivalent to using
`‖g‖_∞`). Integrals are Lebesgue/Bochner integrals (the inner one over all of `ℝ`).
-/

namespace OMA.S_mo_146805

open MeasureTheory

theorem main :
    ∀ (g : ℝ → ℝ), Differentiable ℝ g → ∀ M : ℝ, (∀ x, |g x| ≤ M) →
      ∀ n : ℕ, 1 ≤ n → ∀ w : ℝ,
        |w * ∫ t in (0 : ℝ)..1, ∫ x : ℝ,
            t ^ n * deriv g (t * w + x * Real.sqrt (1 - t ^ 2)) * Real.exp (-x ^ 2 / 2)| ≤
          8 * Real.sqrt Real.pi * M := by
  sorry

end OMA.S_mo_146805
