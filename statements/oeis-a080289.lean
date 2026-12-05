import Mathlib

/-!
# A080289: Every even integer > 210 is the sum of two coprime composite numbers

Source: https://oeis.org/A080289
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

Conjecture: For all even n > 210, n is the sum of two coprime composite numbers.
-/

namespace OMA.S_oeis_a080289

theorem main :
    ∀ n : ℕ, 210 < n → Even n →
      ∃ a b : ℕ, 1 < a ∧ ¬ Nat.Prime a ∧ 1 < b ∧ ¬ Nat.Prime b ∧
        Nat.Coprime a b ∧ a + b = n := by
  sorry

end OMA.S_oeis_a080289
