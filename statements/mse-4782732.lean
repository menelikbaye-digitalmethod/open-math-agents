import Mathlib

/-!
# Weak Goldbach for odd integers up to 99

Source: https://math.stackexchange.com/questions/4782732
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

This finite portion of the weak Goldbach assertion covers every odd
integer from 7 through 99. The representations in this interval
can all use 3 as one of the three prime summands.
-/

namespace OMA.S_mse_4782732

theorem main : ∀ (n : ℕ) (hlo : 7 ≤ n) (hhi : n ≤ 99) (hn : n % 2 = 1),
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = 3 + p + q := by
  sorry

end OMA.S_mse_4782732
