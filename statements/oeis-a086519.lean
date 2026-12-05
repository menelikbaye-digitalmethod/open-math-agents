import Mathlib

/-!
# OEIS A086519: a(n) is the least prime not already used such that (a(n)+a(n-1))/2 is prime.

Source: https://oeis.org/A086519
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

After the first term, every member = 7 (mod 12).
Conjecture: every prime of the form 12k+7 is a member.
-/

namespace OMA.S_oeis_a086519

noncomputable def a : ℕ → ℕ
  | 0 => 3
  | n + 1 =>
    sInf {p : ℕ | p.Prime ∧ (∀ i : Fin (n + 1), a i.val ≠ p) ∧
      ∃ q : ℕ, q.Prime ∧ a n + p = 2 * q}

theorem main : ∀ p : ℕ, p.Prime → p % 12 = 7 → ∃ n : ℕ, a n = p := by
  sorry

end OMA.S_oeis_a086519
