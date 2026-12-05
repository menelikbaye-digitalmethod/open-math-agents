import Mathlib

/-!
# A minimum of a quadratic on a two-coordinate simplex

For n = 2 in the question, write the quadratic restricted to x₁ + x₂ = 1
as a x₁² + b x₁x₂ + c x₂². If a - b + c > 0, it has a global minimum on
that line. This also gives a minimum on the usual nonnegative simplex
whenever the minimizing point lies in it.

Source: https://mathoverflow.net/questions/161366
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_161366

theorem main : ∀ a b c : ℝ, 0 < a - b + c →
    ∃ t : ℝ, ∀ x : ℝ,
      a * t ^ 2 + b * t * (1 - t) + c * (1 - t) ^ 2 ≤
      a * x ^ 2 + b * x * (1 - x) + c * (1 - x) ^ 2 := by sorry

end OMA.S_mo_161366