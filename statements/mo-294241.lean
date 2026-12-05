import Mathlib

/-!
# Homogeneous inequalities define a cone
The question observes that the solution set is closed under nonnegative
scaling. This is the two-dimensional case with one linear and one quadratic
inequality, written in coordinates.

Source: https://mathoverflow.net/questions/294241
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_294241

theorem main : ∀ (a b c u v x y t : ℝ),
    0 ≤ t → 0 ≤ u*x + v*y → 0 ≤ a*x^2 + b*x*y + c*y^2 →
    0 ≤ u*(t*x) + v*(t*y) ∧
      0 ≤ a*(t*x)^2 + b*(t*x)*(t*y) + c*(t*y)^2 := by sorry

end OMA.S_mo_294241