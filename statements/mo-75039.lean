import Mathlib

/-!
# A modular-inverse maximum for N = 7

For N = 7 in the question, the maximum of i + μ(i) is 9. The theorem
checks all possible i and inverse representatives k and exhibits i = 4,
k = 5 as a maximizing pair.

Source: https://mathoverflow.net/questions/75039
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_75039

theorem main : (∀ i k : ℕ, 1 ≤ i → i < 7 → 1 ≤ k → k < 7 →
      (7 - i) * k % 7 = 1 → i + k ≤ 9) ∧
    (∃ i k : ℕ, 1 ≤ i ∧ i < 7 ∧ 1 ≤ k ∧ k < 7 ∧
      (7 - i) * k % 7 = 1 ∧ i + k = 9) := by sorry

end OMA.S_mo_75039