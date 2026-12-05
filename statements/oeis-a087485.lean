import Mathlib

/-!
# A087485: Odd numbers m such that 2*m - sigma(m) = 6

Source: https://oeis.org/A087485
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Drafted in an earlier generic agent run; audited against the source statement before submission.

Odd numbers m such that 2*m - sigma(m) = 6 (where a(1) = 7).
Conjecture (Alexander Violette, Jan 24 2026): a term a(n) with n > 1 and
gcd(a(n), 5) = 1 exists.
-/

namespace OMA.S_oeis_a087485

/-- Sum of divisors `sigma(m)`. -/
def sigma (m : ℕ) : ℕ :=
  ∑ d ∈ m.divisors, d

theorem main :
    ∃ m : ℕ, 7 < m ∧ Odd m ∧ 2 * m = sigma m + 6 ∧ Nat.Coprime m 5 := by
  sorry

end OMA.S_oeis_a087485
