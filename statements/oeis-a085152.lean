import Mathlib

/-!
# OEIS A085152: All prime factors of n and n+1 are <= 5. (Related to the abc conjecture.)

Source: https://oeis.org/A085152
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

The ABC conjecture would imply that there ought to be only finitely many pairs
of adjacent integers whose prime factors are limited to {2, 3, 5} (D. Rusin).
-/

namespace OMA.S_oeis_a085152

theorem main :
    {n : ℕ | 0 < n ∧ (∀ p : ℕ, p.Prime → p ∣ n → p ≤ 5) ∧
      (∀ p : ℕ, p.Prime → p ∣ n + 1 → p ≤ 5)}.Finite := by
  sorry

end OMA.S_oeis_a085152
