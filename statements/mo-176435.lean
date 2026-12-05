import Mathlib

/-!
# Failure of invariance without conditions on the nonlinear terms

For n = 1 and c₁ = 1 in the question, choose the smooth functions f₁ = 1
and g₁ = 0. The solution x(t) = t, y(t) = 1 starts in S but its
coordinates sum to 3/2 at time 1/2. Thus the stated assumptions alone do
not guarantee positive invariance; further conditions on f₁ and g₁ are needed.

Source: https://mathoverflow.net/questions/176435
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_176435

theorem main : ∃ x y : ℝ → ℝ,
    (∀ t : ℝ, HasDerivAt x 1 t ∧ HasDerivAt y 0 t) ∧
    x 0 = 0 ∧ y 0 = 1 ∧ x (1 / 2) + y (1 / 2) ≠ 1 := by sorry

end OMA.S_mo_176435