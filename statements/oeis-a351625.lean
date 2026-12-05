import Mathlib

/-!
# OEIS A351625: smallest unused number sharing a factor with the largest previous term

Source: https://oeis.org/A351625
Credit: Sudharsan Rajendiran

A351625 (offset 1): a(1) = 1, a(2) = 2; for n > 2, a(n) is the smallest positive number that has
not appeared that shares a factor with the largest previous term. The entry states that it is
conjectured that this is a permutation of the positive integers; we state this conjecture.

Conventions: `terms k` is the list `[a (k+2), ..., a 2, a 1]` (newest first), so `terms 0 = [2, 1]`.
The next term after the list `l` is the least `m > 0` not in `l` with `gcd m (max of l) > 1`, where
the maximum of `l` is `l.foldr max 0`. `a n` is read off from the reversed list; `a 0` is a junk value
outside the offset.
-/

namespace OMA.S_oeis_a351625

/-- The next term after the earlier terms `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.foldr max 0)}

/-- `terms k = [a (k+2), ..., a 1]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A351625(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a351625
