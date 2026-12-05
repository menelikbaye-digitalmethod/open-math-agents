import Mathlib

/-!
# A scalar instance with no minimizer

In the one-dimensional case of the question, set A = B = C = 1. The
objective is |1+z|² for |z|<1. It is positive at every feasible z but can
be made arbitrarily close to zero, so the infimum is not attained. Thus an
argmin need not exist under the question's strict entrywise constraint.

Source: https://mathoverflow.net/questions/385098
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_385098

theorem main : (∀ z : ℂ, ‖z‖ < 1 → 0 < ‖1 + z‖ ^ 2) ∧
    (∀ ε : ℝ, 0 < ε → ∃ z : ℂ, ‖z‖ < 1 ∧ ‖1 + z‖ ^ 2 < ε) := by sorry

end OMA.S_mo_385098