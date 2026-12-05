import Mathlib

/-!
# OEIS A359663: smallest unused number sharing a factor with a Champernowne digit sum

Source: https://oeis.org/A359663
Credit: Sudharsan Rajendiran

A359663: `a(1) = 1`; for `n > 1`, `a(n)` is the smallest positive number which has not appeared
that shares a factor with the sum of the first `n` terms of the Champernowne string starting from
1 (A033307: 1, 2, ..., 9, 1, 0, 1, 1, ...). The entry (Scott R. Shannon) conjectures that the
sequence is a permutation of the positive integers. We state this as `Set.BijOn a` from the
positive integers onto the positive integers.

Conventions: `champ k` is the `k`-th digit (0-based) of the concatenation of the decimal
expansions of `1, 2, 3, ...` (taken from the concatenation for `1, ..., k+1`, which has more than
`k` digits); `csum n = Sum_{k < n} champ k`. Sharing a factor means `1 < Nat.gcd m (csum n)`.
`terms k` is the list `[a(k+1), ..., a(1)]` (newest first) and `a n = (terms (n - 1)).headD 0`.
-/

namespace OMA.S_oeis_a359663

/-- A033307 (0-based): the `k`-th digit of the Champernowne string 123456789101112... -/
def champ (k : ℕ) : ℕ :=
  ((List.range' 1 (k + 1)).flatMap (fun m => (Nat.digits 10 m).reverse)).getD k 0

/-- Sum of the first `n` digits of the Champernowne string. -/
def csum (n : ℕ) : ℕ := ∑ k ∈ Finset.range n, champ k

/-- The next term after the terms `l` (newest first): here `l.length + 1` is its index. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ m ∉ l ∧ 1 < Nat.gcd m (csum (l.length + 1))}

/-- `terms k = [a(k+1), ..., a(1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A359663(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).headD 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a359663
