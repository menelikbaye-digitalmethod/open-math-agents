import Mathlib

/-!
# OEIS A075409: a(n) is the smallest m such that n!-m and n!+m are both primes.

Source: https://oeis.org/A075409
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

According to Goldbach's conjecture, a(n) always exists with a(n) = A047160(n!).
-/

namespace OMA.S_oeis_a075409

/-- Conjecture: for every `n ≥ 2`, there exists `m < n!` such that `n! - m` and `n! + m` are both prime. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n →
      ∃ m : ℕ, m < n.factorial ∧ Nat.Prime (n.factorial - m) ∧ Nat.Prime (n.factorial + m) := by sorry

end OMA.S_oeis_a075409
