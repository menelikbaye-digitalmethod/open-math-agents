import Mathlib

/-!
# OEIS A368559: least unused number containing the digits of the previous difference

Source: https://oeis.org/A368559
Credit: Sudharsan Rajendiran

A368559 (offset 1): `a(1) = 1`, `a(2) = 2`; for `n > 2`, `a(n)` is the smallest positive number not
occurring earlier such that `a(n)` contains all the distinct digits of `a(n-1) - a(n-2)`. It starts
`1, 2, 10, 8, 12, 4, 18, 14, 24, 100, 67, ...`. The entry conjectures that the sequence is a
permutation of the positive integers.

Conventions: the digits of a difference are those of its absolute value (e.g. `a(5) = 12` since
`a(4) - a(3) = 8 - 10 = -2`), computed in `ℕ` as `(x - y) + (y - x)`; containing all its distinct
digits means `(Nat.digits 10 d).toFinset ⊆ (Nat.digits 10 k).toFinset`. The candidate set is never
empty, and the next term is its `sInf`. `terms k` lists `a(1), ..., a(k+2)`, newest first; `a 0 = 0`
is a placeholder outside the offset. This reproduces the first 3000 terms of the b-file. A
permutation of the positive integers is stated as `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a368559

/-- The term following the earlier terms `l` (newest first, at least two of them). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧
    (Nat.digits 10 (l.getD 0 0 - l.getD 1 0 + (l.getD 1 0 - l.getD 0 0))).toFinset ⊆
      (Nat.digits 10 k).toFinset}

/-- `terms k` lists `a(1), ..., a(k+2)`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A368559(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else if n = 1 then 1 else (terms (n - 2)).headD 0

/-- Conjecture: A368559 is a permutation of the positive integers. -/
theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a368559
