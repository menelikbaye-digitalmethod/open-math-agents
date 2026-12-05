import Mathlib

/-!
# Clearing denominators in a two-term reciprocal sum
The question notes that the root problem can be reduced to a polynomial
problem by multiplying denominators. This is the case of two terms and p = 1,
away from the two poles.

Source: https://mathoverflow.net/questions/120545
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_120545

theorem main : ∀ a b c d u v x : ℝ, a+b*x ≠ 0 → c+d*x ≠ 0 →
    (u/(a+b*x) + v/(c+d*x) = 0 ↔ u*(c+d*x)+v*(a+b*x) = 0) := by sorry

end OMA.S_mo_120545