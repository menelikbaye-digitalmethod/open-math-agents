import Mathlib

/-!
# A radial Fourier differential inequality

Source: https://mathoverflow.net/questions/129248/on-a-differential-inequality
Question by Liviu Nicolaescu. Lean statement prepared for @seanm27lol.

Nicolaescu asks whether his class of nonnegative Schwartz functions on the real line
contains a function whose restriction to the nonnegative half-line is not completely
monotone. For any positive dimension, form the Fourier transform of
`x ↦ w (‖x‖² / 2)`, with phase `exp (−i ⟪x, ξ⟫)`. Its restriction to the first
coordinate axis is the real, even function `g(t) = f(t² / 2)`. Condition (2) of
the question is `|g''(t)| < |g''(0)|` for every positive `t`.

Differentiating the Fourier integral twice along this axis inserts the factor
`−(x 0)²`. The sine integrates to zero by reflection. The integrands and their
first two derivatives in frequency have integrable majorants by Schwartz decay.
Thus the two integrals below give the two sides of condition (2) directly,
using the phase normalization of the question. Radial invariance permits the
fixed axis in every dimension. The parameter `n + 1` ranges over all positive
dimensions. Since `w` is smooth across zero, complete monotonicity is equivalent
to all alternating derivatives being nonnegative at every positive real.
-/

namespace OMA.S_mo_129248

open MeasureTheory

theorem main :
    ∃ w : SchwartzMap ℝ ℝ,
      (∀ s : ℝ, 0 ≤ w s) ∧
      (¬ ∀ k : ℕ, ∀ s : ℝ, 0 < s → 0 ≤ (-1 : ℝ) ^ k * iteratedDeriv k (⇑w) s) ∧
      ∀ (n : ℕ) (t : ℝ), 0 < t →
        |∫ x : EuclideanSpace ℝ (Fin (n + 1)),
            (x 0) ^ 2 * w (‖x‖ ^ 2 / 2) * Real.cos (t * x 0)| <
          ∫ x : EuclideanSpace ℝ (Fin (n + 1)), (x 0) ^ 2 * w (‖x‖ ^ 2 / 2) := by
  sorry

end OMA.S_mo_129248
