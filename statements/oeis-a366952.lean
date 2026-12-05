import Mathlib

/-!
# OEIS A366952: least unused number sharing a factor with n (not equal to n) and with a(n-1)

Source: https://oeis.org/A366952
Credit: Sudharsan Rajendiran

A366952 (offset 1): `a(1) = 1`, `a(2) = 4`; for `n > 2`, `a(n)` is the smallest positive number that
has not yet appeared, that shares a factor with `n` but does not equal `n`, and shares a factor
with `a(n-1)`. Scott R. Shannon conjectured (in the OEIS entry, Oct 2023) that the sequence is a
permutation of the positive integers.

Conventions: `terms k` is the list `[a(k+2), ..., a(2), a(1)]` (newest first), and
`terms (k + 1) = next (k + 3) (terms k) :: terms k`, where `next n l` is
`sInf {m | 0 < m ∧ m ∉ l ∧ 1 < gcd m n ∧ m ≠ n ∧ 1 < gcd m p}` with `p` the head of `l`
(sharing a factor means `gcd > 1`). The set is nonempty: it contains all unused multiples of
`n * p` other than `n` (here `p ≥ 2`, since every term after `a(1)` shares a factor with its
index). `a n` for `n ≥ 1` is the element at position `n - 1` of the reversed list `terms (n - 1)`;
the value at `0` is junk and the conjecture concerns `n ≥ 1` only.
-/

namespace OMA.S_oeis_a366952

/-- The term with index `n` after the list `l` of previous terms (newest first). -/
noncomputable def next (n : ℕ) (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m n ∧ m ≠ n ∧ 1 < Nat.gcd m (l.headD 0)}

/-- `terms k = [a(k+2), ..., a(2), a(1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [4, 1]
  | k + 1 => next (k + 3) (terms k) :: terms k

/-- A366952(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a366952
