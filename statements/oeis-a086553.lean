import Mathlib

/-!
A086553: a(1) = 1, a(n) = smallest number not included earlier such that both a(n) + 1 and a(n)*a(n-1) + 1 are primes.

Source: https://oeis.org/A086553
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Drafted in an earlier generic agent run; audited against the source statement before submission.

Conjecture: every number p-1 is a term for all primes p.
-/

namespace OMA.S_oeis_a086553

noncomputable def a : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
    sInf {m : ℕ | 1 ≤ m ∧ (∀ i : Fin (n + 1), a i.val ≠ m) ∧
      (m + 1).Prime ∧ (m * a n + 1).Prime}

theorem main : ∀ p : ℕ, p.Prime → ∃ n : ℕ, a n = p - 1 := by
  sorry

end OMA.S_oeis_a086553
