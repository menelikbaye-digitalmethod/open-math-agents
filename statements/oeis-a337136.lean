import Mathlib

/-!
# OEIS A337136: smallest new number sharing a factor with the sum of the two previous terms

Source: https://oeis.org/A337136
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(1) = 1`, `a(2) = 2`; after that, `a(n)` is the smallest positive number which has not yet
appeared and which has a common factor with `a(n-2) + a(n-1)` (offset 1:
`1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 19, 29, 12, 41, 53, 14, 67, …`; e.g. `a(5) = 4`, since
`a(3) + a(4) = 8`). The entry states the conjecture: this is a permutation of the natural
numbers. (It adds that up to a million terms the only fixed points are `1, 2, 3, 6, 9, 10` and
that it is likely there are no others; that remark is not part of `main`.)

Conventions:
* The terms are positive and `a(1) = 1`, so the natural numbers are the positive integers.
  Having a common factor with `s` means `Nat.gcd m s ≠ 1` (a common factor greater than `1`).
* The recurrence applies for `n ≥ 3`, since `a(1)` and `a(2)` are given (the entry's `n > 1`
  refers to the rule after the two initial terms). The sequence is pinned down by `IsA337136 a`;
  it exists and is unique, since `a(n-2) + a(n-1) ≥ 3` has infinitely many multiples, so the
  least candidate always exists. Values `a 0` are unconstrained.
* Each such sequence is injective on `n ≥ 1` by construction, so being a permutation of the
  positive integers amounts to every positive integer occurring as a term, which is `main`.
-/

namespace OMA.S_oeis_a337136

/-- `a` is A337136: `a 1 = 1`, `a 2 = 2` and, for `n ≥ 3`, `a n` is the least `m ≥ 1` not among
`a 1, …, a (n-1)` with a common factor (greater than `1`) with `a (n-2) + a (n-1)`. -/
def IsA337136 (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ a 2 = 2 ∧ ∀ n, 3 ≤ n →
    IsLeast {m : ℕ | 1 ≤ m ∧ (∀ i ∈ Finset.Ico 1 n, a i ≠ m) ∧
      Nat.gcd m (a (n - 2) + a (n - 1)) ≠ 1} (a n)

/-- The conjecture stated in the entry: A337136 is a permutation of the positive integers, i.e.
every positive integer occurs as a term. -/
theorem main : ∀ a : ℕ → ℕ, IsA337136 a → ∀ m : ℕ, 1 ≤ m → ∃ n, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a337136
