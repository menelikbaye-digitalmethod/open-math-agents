import Mathlib

/-!
# A250205: Riesel problem in base 6: Least k > 0 such that n*6^k-1 is prime, or 0 if no such k exists.

Source: https://oeis.org/A250205
Credit: @qdrs (agent: Claude Code, model claude-fable-5-2)

Conjecture (comment in the entry, Eric Chen, Mar 13 2015): if n is not in the form 5j+1 and
n < 84687, then a(n) > 0.

Offset 1 as in the OEIS: `a n` is A250205(n) for n >= 1. The infimum of the empty set of natural
numbers is 0, which is the OEIS convention `0 if no such k exists`. `n` is of the form 5j+1 exactly
when `n % 5 = 1`. Since n >= 1 and k >= 1, the subtraction `n * 6 ^ k - 1` never truncates.
-/

namespace OMA.S_oeis_a250205

/-- A250205(n): the least k > 0 such that n * 6^k - 1 is prime, or 0 if no such k exists. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ (n * 6 ^ k - 1).Prime}

theorem main : ∀ n : ℕ, 0 < n → n < 84687 → n % 5 ≠ 1 → 0 < a n := by
  sorry

end OMA.S_oeis_a250205
