import Mathlib

/-!
# Interval precedence as four endpoint inequalities
The question describes interval precedence by four coordinate comparisons.
For intervals with ordered real endpoints, these four comparisons are
equivalent to the right endpoint of the first being strictly before the
left endpoint of the second.

Source: https://mathoverflow.net/questions/106892
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_106892

theorem main : ∀ a b c d : ℝ, a ≤ b → c ≤ d →
    (b < c ↔ a < c ∧ a < d ∧ b < c ∧ b < d) := by sorry

end OMA.S_mo_106892