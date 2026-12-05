import Mathlib

/-!
# A two-approximation from min-sum paths

For nonnegative path costs, any pair whose total cost is no larger than a
comparison pair has maximum cost at most twice the comparison pair's maximum.
Consequently, a minimum-total-cost feasible pair is a two-approximation for
the min-max objective on the same feasible set. This elementary bound assumes
such a pair can be obtained; it does not address the separate delay-constrained
computational questions.

Source: https://mathoverflow.net/questions/388570
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_388570

theorem main : ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b →
  a + b ≤ c + d → max a b ≤ 2 * max c d := by sorry

end OMA.S_mo_388570