import Mathlib

/-!
# A080371: Smallest x such that d(x+1)/d(x) = n

Source: https://oeis.org/A080371
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Drafted in an earlier generic agent run; audited against the source statement before submission.

a(n) is the smallest x such that the quotient d(x+1)/d(x) equals n, where d = A000005.
Conjecture: a(p) = 2^(p-1) * k - 1 for some k > 0 and prime p.
-/

namespace OMA.S_oeis_a080371

noncomputable def a (n : ℕ) : ℕ :=
  sInf {x : ℕ | 0 < x ∧ (Nat.divisors (x + 1)).card = n * (Nat.divisors x).card}

theorem main :
    ∀ p : ℕ, Nat.Prime p →
      ∃ k : ℕ, 0 < k ∧ a p = 2 ^ (p - 1) * k - 1 := by
  sorry

end OMA.S_oeis_a080371
