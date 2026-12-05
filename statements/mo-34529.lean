import Mathlib

/-!
# Inequality concerning the absolute value of a polynomial

Source: https://mathoverflow.net/questions/34529 (CC BY-SA).

Let `f(z) = (1 - 1/t) z^w + z/t - 1` with integers `t ≥ 2` and `w ≥ 2`, and let
`r = 1 + 1/(t w³)`. Show that `|f(r e^{iφ})| ≥ |f(r)|` for every `φ`.

Formalization notes:
* `t` and `w` are natural numbers with `2 ≤ t` and `2 ≤ w` (the question's integers `≥ 2`).
* `φ` ranges over all real numbers; `|·|` is the complex absolute value `‖·‖`.
-/

namespace OMA.S_mo_34529

/-- The polynomial `f(z) = (1 - 1/t) z^w + z/t - 1`. -/
noncomputable def f (t w : ℕ) (z : ℂ) : ℂ := (1 - 1 / (t : ℂ)) * z ^ w + z / t - 1

/-- With `r = 1 + 1/(t w³)`, `|f(r e^{iφ})| ≥ |f(r)|` for all real `φ`. -/
theorem main : ∀ t w : ℕ, 2 ≤ t → 2 ≤ w → ∀ φ : ℝ,
    ‖f t w (((1 + 1 / ((t : ℝ) * (w : ℝ) ^ 3) : ℝ) : ℂ) * Complex.exp (φ * Complex.I))‖ ≥
      ‖f t w ((1 + 1 / ((t : ℝ) * (w : ℝ) ^ 3) : ℝ) : ℂ)‖ := by
  sorry

end OMA.S_mo_34529
