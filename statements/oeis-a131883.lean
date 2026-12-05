import Mathlib

/-!
# A131883: a(n) = the minimum value from among (phi(n+1),phi(n+2),phi(n+3),...,phi(2n)), where phi(m) (A000010) is the number of positive integers which are coprime to m and are <= m.

Source: https://oeis.org/A131883
Credit: @faddat

OEIS A131883 (offset 1) begins 1, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 8, 8, 8, 8, 8,
8, 8, 8, 8, 8, 8, 8, 12, 12, 12, ... The entry contains the comment:

  Conjecture: After omitting multiple occurrences we get A036912. - Vladeta Jovovic, Oct 31 2007.
  This conjecture has been established by Max Alekseyev - see link below.

A036912 (1, 2, 4, 6, 8, 12, 16, 20, 24, 32, 36, 40, 48, 64, ...) is defined as the indices of the
left-to-right maxima in A057635, where A057635(n) is the largest m with phi(m) = n, or 0 if there
is no such m; in the words of that entry, a number m belongs to A036912 iff
A057635(k) < A057635(m) for all k < m (indices are positive, the offset of A057635 being 1).

Interpretation choices. `a n` is the minimum of phi(k) over n+1 <= k <= 2n, written as the infimum
(in the natural numbers, where every nonempty set has a least element) of the set of these values;
it is used only for n >= 1, where the range is nonempty. `M n` is A057635(n), written as the
supremum of the set of m with phi(m) = n: for n >= 1 this set is finite, so the supremum is its
largest element, and the supremum of the empty set of natural numbers is 0, which is exactly the
convention of A057635. `A036912` is the set of terms of A036912, by its defining property. The
sequence A036912 is the increasing enumeration of this set, so the conjecture says that A131883
is nondecreasing (so that omitting repeated values leaves an increasing sequence) and that its set
of values is exactly the set of terms of A036912. Both parts are stated.
-/

namespace OMA.S_oeis_a131883

/-- OEIS A131883 (offset 1): the minimum of phi(k) over n+1 <= k <= 2n. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {v : ℕ | ∃ k : ℕ, n + 1 ≤ k ∧ k ≤ 2 * n ∧ Nat.totient k = v}

/-- OEIS A057635: the largest m with phi(m) = n, or 0 if there is none. -/
noncomputable def M (n : ℕ) : ℕ := sSup {m : ℕ | Nat.totient m = n}

/-- The set of terms of OEIS A036912: positive t with A057635(k) < A057635(t) for all
positive k < t. -/
def A036912 : Set ℕ := {t : ℕ | 1 ≤ t ∧ ∀ k : ℕ, 1 ≤ k → k < t → M k < M t}

/-- A131883 is nondecreasing and its set of values is the set of terms of A036912. -/
theorem main : (∀ n : ℕ, 1 ≤ n → a n ≤ a (n + 1)) ∧
    {v : ℕ | ∃ n : ℕ, 1 ≤ n ∧ a n = v} = A036912 := by
  sorry

end OMA.S_oeis_a131883
