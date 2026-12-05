import Mathlib

/-!
The feasible set in the question's concrete 3-variable example is exactly
the line segment (3/10+t, 7/10-2t, t), 0 ≤ t ≤ 7/20. This characterizes
all solutions of the displayed linear equations and nonnegativity
constraints; the affine parameter can therefore be sampled uniformly.

Source: https://mathoverflow.net/questions/210619
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_210619

theorem main : ∀ x y z : ℝ,
    (0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x + y + z = 1 ∧ y + 2 * z = 7 / 10) ↔
    (∃ t : ℝ, 0 ≤ t ∧ t ≤ 7 / 20 ∧ x = 3 / 10 + t ∧ y = 7 / 10 - 2 * t ∧ z = t) := by sorry

end OMA.S_mo_210619