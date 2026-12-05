import Mathlib

/-!
# OEIS A074386: Numbers k such that sigma(k) is the square of a prime.

Source: https://oeis.org/A074386
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

Conjecture (implied by the Goormaghtigh conjecture, via Bennett-Levin 2015 for prime powers):
the only `k` such that `sigma(k)` is the square of a prime are `3`, `81 = 3^4` and
`400 = 5^2 * 2^4`.
-/

namespace OMA.S_oeis_a074386

/-- Conjecture: the only integers `k` for which `sigma(k)` is the square of a prime are 3, 81, and 400. -/
theorem main :
    ∀ k : ℕ, (∃ r : ℕ, Nat.Prime r ∧ ArithmeticFunction.sigma 1 k = r ^ 2) ↔
      k = 3 ∨ k = 81 ∨ k = 400 := by sorry

end OMA.S_oeis_a074386
