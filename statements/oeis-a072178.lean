import Mathlib

/-!
# A072178: Smallest factorial containing exactly n 4's

Source: https://oeis.org/A072178
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

Conjecture:
No factorial `k!` contains exactly `9` occurrences of the digit `4` in its base-10 representation
(so `a(9) = 0`).

Conventions:
- The number of `4`'s in `k!` is `(Nat.digits 10 (Nat.factorial k)).count 4`.
-/

namespace OMA.S_oeis_a072178

theorem main : ∀ k : ℕ, (Nat.digits 10 (Nat.factorial k)).count 4 ≠ 9 := by
  sorry

end OMA.S_oeis_a072178
