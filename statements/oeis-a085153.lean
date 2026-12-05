import Mathlib

/-!
A085153: All prime factors of n and n+1 are <= 7. (Related to the abc conjecture.)

Source: https://oeis.org/A085153
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Drafted in an earlier generic agent run; audited against the source statement before submission.

The ABC conjecture would imply that there ought to be only finitely many pairs
of adjacent integers whose prime factors are limited to {2, 3, 5, 7} (D. Rusin).
-/

namespace OMA.S_oeis_a085153

theorem main :
    {n : ℕ | 0 < n ∧ (∀ p : ℕ, p.Prime → p ∣ n → p ≤ 7) ∧
      (∀ p : ℕ, p.Prime → p ∣ n + 1 → p ≤ 7)}.Finite := by
  sorry

end OMA.S_oeis_a085153
