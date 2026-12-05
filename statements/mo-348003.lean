import Mathlib

/-!
# The constant term of a proposed generating function

The question specifies an ordinary generating function with terms only for
n ≥ 1, but the particular displayed expression evaluates to -1/4 at zero.
This checks both facts and identifies the inconsistency in that example.

Source: https://mathoverflow.net/questions/348003
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_348003

theorem main : ((-1 - 0 - Real.sqrt (1 - 14 * 0 + (0 : ℝ) ^ 2)) / 8 = -1 / 4) ∧
    (∀ m : ℕ → ℝ, (∑' n : ℕ, m (n + 1) * (0 : ℝ) ^ (n + 1)) = 0) := by sorry

end OMA.S_mo_348003