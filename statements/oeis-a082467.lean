import Mathlib

/-!
# A082467: Least k>0 such that n-k and n+k are both primes.

Source: https://oeis.org/A082467
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Drafted in an earlier generic agent run; audited against the source statement before submission.

The existence of k>0 for all n >= 4 is equivalent to the strong Goldbach Conjecture that every even number >= 8 is the sum of two distinct primes.
-/

namespace OMA.S_oeis_a082467

theorem main :
    ∀ n : ℕ, 4 ≤ n → ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (n - k) ∧ Nat.Prime (n + k) := by
  sorry

end OMA.S_oeis_a082467
