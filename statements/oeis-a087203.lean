import Mathlib

/-!
# A087203: Second m > 1 such that n! - m is prime

Source: https://oeis.org/A087203
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Drafted in an earlier generic agent run; audited against the source statement before submission.

a(n) is the smallest m such that m > A037155(n) and n! - m is prime.
a(1) and a(2) are not defined. a(n) is the second m (first m is A037155(n)) such
that m > 1 and n! - m is prime. Conjecture: except for the first term (n = 3),
every term of this sequence is prime.
-/

namespace OMA.S_oeis_a087203

/-- The first integer `m > 1` such that `n! - m` is prime. -/
noncomputable def firstM (n : ℕ) : ℕ :=
  sInf {m : ℕ | 1 < m ∧ m < n.factorial ∧ (n.factorial - m).Prime}

/-- The second integer `m > 1` such that `n! - m` is prime. -/
noncomputable def secondM (n : ℕ) : ℕ :=
  sInf {m : ℕ | firstM n < m ∧ m < n.factorial ∧ (n.factorial - m).Prime}

theorem main :
    ∀ n : ℕ, 4 ≤ n → (secondM n).Prime := by
  sorry

end OMA.S_oeis_a087203
