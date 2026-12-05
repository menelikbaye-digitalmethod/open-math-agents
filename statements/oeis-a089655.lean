import Mathlib

/-!
# A089655: Denominator of A(n) making A(n)*(n^(2k)-1)*B(2k) integral

Source: https://oeis.org/A089655
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

For n >= 2, A(n) is the least rational value > 1 such that
A(n) * (n^(2k) - 1) * B(2k) is an integer for k = 1 up to 200, where B(2k) is
the 2k-th Bernoulli number.
Conjecture: A(n) * (n^(2k) - 1) * B(2k) is an integer for all k > 0.
-/

namespace OMA.S_oeis_a089655

/-- Predicate that q * (n^(2k) - 1) * B_{2k} is an integer. -/
def isIntTerm (n k : ℕ) (q : ℚ) : Prop :=
  ∃ z : ℤ, q * ((n : ℚ) ^ (2 * k) - 1) * bernoulli (2 * k) = (z : ℚ)

theorem main :
    ∀ n : ℕ, 2 ≤ n →
      ∀ q : ℚ,
        IsLeast {r : ℚ | 1 < r ∧ ∀ k ∈ Finset.Icc 1 200, isIntTerm n k r} q →
        ∀ k : ℕ, 1 ≤ k → isIntTerm n k q := by
  sorry

end OMA.S_oeis_a089655
