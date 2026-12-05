import Mathlib

/-!
# One-odd-update predecessors of 1

Source: https://math.stackexchange.com/questions/5011086
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

The question asks for formulas for odd Collatz trajectories with a prescribed
number of odd updates. We formalize the first predecessor case: for n > 1,
one update 3n + 1 followed by halvings reaches 1 exactly for the numbers
(4^j - 1)/3 with j > 1. Requiring n > 1 excludes the starting point 1 itself.
-/

namespace OMA.S_mse_5011086

theorem main : ∀ n : ℕ, 1 < n →
    ((∃ k : ℕ, 3*n + 1 = 2^k) ↔
    (∃ j : ℕ, 1 < j ∧ n = (4^j - 1) / 3)) := by
  sorry

end OMA.S_mse_5011086