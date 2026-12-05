import Mathlib

/-!
# A064537: Limit of the recursion B_[k] = P[k](B_[k-1]), where B_[0] = (1,2,3,4,5,...) and P[k] is the permutation that permutes the entries k+j and 2k + j for all j = 1,..,k.

Source: https://oeis.org/A064537
Credit: @jsnider3

Formalizes the conjecture recorded in OEIS A064537 (Klaus Strassburger, Oct 08 2001):
`Conjectured to be a permutation of the natural numbers.`

Conventions:
* The sequence has offset 1 (data 1, 3, 5, 7, 4, 6, 12, 14, 16, 11, 2, 21, 23, 25, 10, ...), so
  `natural numbers` here means the positive integers `{n : ℕ | 0 < n}` (matching `B_[0] = (1,2,3,...)`).
* For `k ≥ 1`, `P k` is the involution on `ℕ` swapping `k + j` and `2*k + j` for `j = 1, ..., k`
  (i.e. swapping `[k + 1, 2*k]` with `[2*k + 1, 3*k]` and fixing all other indices).
* The recursion `B_[k] = P[k](B_[k-1])` permutes the entries at those positions:
  `B 0 n = n` and `B (k + 1) n = B k (P (k + 1) n)`.
* For every `n ≥ 1` and every `k ≥ n`, `P k` fixes `1, ..., k` and therefore fixes `n`, so
  `B k n` stabilizes at `B n n` (already equal to `B (n - 1) n`). Thus `a n := B n n` is the
  exact pointwise limit of `B k n` as `k → ∞`.
* `a` being a permutation of the positive integers is stated as
  `Set.BijOn a {n : ℕ | 0 < n} {n : ℕ | 0 < n}`.
-/

namespace OMA.S_oeis_a064537

/-- The involution `P[k]` swapping positions `k + j` and `2*k + j` for `1 ≤ j ≤ k`. -/
def P (k n : ℕ) : ℕ :=
  if k + 1 ≤ n ∧ n ≤ 2 * k then n + k
  else if 2 * k + 1 ≤ n ∧ n ≤ 3 * k then n - k
  else n

/-- The `k`-th iterate `B_[k]` of the recursion `B_[0](n) = n`, `B_[k] = P[k](B_[k-1])`. -/
def B : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => B k (P (k + 1) n)

/-- The `n`-th term `a(n)` of A064537 (1-indexed), equal to `lim_{k → ∞} B_[k](n)`. -/
def a (n : ℕ) : ℕ := B n n

/-- The conjecture recorded in A064537: `a` is a permutation of the positive integers. -/
theorem main : Set.BijOn a {n : ℕ | 0 < n} {n : ℕ | 0 < n} := by
  sorry

end OMA.S_oeis_a064537
