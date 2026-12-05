import Mathlib

/-!
# A046133: Primes p such that p + 12 is also prime

Source: https://oeis.org/A046133
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

Conjecture:
There are infinitely many primes p such that p + 12 is also prime.
(Using the Elliott-Halberstam conjecture, Maynard proves there are infinitely many such primes.)
-/

namespace OMA.S_oeis_a046133

/-- Conjecture: There are infinitely many primes p such that p + 12 is also prime. -/
theorem main : {p : ℕ | Nat.Prime p ∧ Nat.Prime (p + 12)}.Infinite := by
  sorry

end OMA.S_oeis_a046133
