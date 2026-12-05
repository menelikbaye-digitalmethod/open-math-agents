import Mathlib

/-!
# MathOverflow 338881, the rectangle estimate

Source: https://mathoverflow.net/questions/338881

The question asks for a quantitative lower bound on the Ahlfors four-point constant
of a rectangle. For side lengths w and h, the bound here is
one half of the squared ratio min(w,h) / (w+h).

The perimeter is parametrized by distance around an axis-aligned representative,
starting at the lower left. Every Euclidean rectangle is congruent to this one.
The interval is half-open so each boundary point is parametrized once.
Four strictly increasing parameters give four different points in cyclic order.
Every quadruple with the required separation has this order after a cyclic shift
and possibly a reversal, both of which preserve the ratio. The complex norm gives
Euclidean distance and the infimum over the ratios is the constant in the question.

MathOverflow status: the rectangle estimate had no posted answer.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_338881

/-- Perimeter parametrization for width w and height h. -/
noncomputable def boundary (w h t : ℝ) : ℂ :=
  if t ≤ w then ⟨t, 0⟩
  else if t ≤ w + h then ⟨w, t - w⟩
  else if t ≤ 2 * w + h then ⟨2 * w + h - t, h⟩
  else ⟨0, 2 * (w + h) - t⟩

/-- The four-point ratio on a cyclically ordered quadruple. -/
noncomputable def ratio (a b c d : ℂ) : ℝ :=
  (‖a - c‖ * ‖b - d‖) / (‖a - b‖ * ‖c - d‖ + ‖a - d‖ * ‖b - c‖)

/-- The Ahlfors constant of the rectangle with side lengths w and h. -/
noncomputable def rectangleConstant (w h : ℝ) : ℝ :=
  sInf {r | ∃ a b c d : ℝ, 0 ≤ a ∧ a < b ∧ b < c ∧ c < d ∧ d < 2 * (w + h) ∧
    r = ratio (boundary w h a) (boundary w h b) (boundary w h c) (boundary w h d)}

theorem main : ∀ (w h : ℝ), 0 < w → 0 < h →
    (min w h / (w + h)) ^ 2 / 2 ≤ rectangleConstant w h := by
  sorry

end OMA.S_mo_338881
