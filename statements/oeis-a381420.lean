import Mathlib

/-!
# OEIS A381420: Smallest unused number sharing a factor with a(n-1) and of different binary weight

Source: https://oeis.org/A381420
Credit: Sudharsan Rajendiran

A381420 (offset 1): `a(1) = 1`, `a(2) = 3`; for `n > 2`, `a(n)` is the smallest unused positive
number that shares a factor with `a(n-1)` and has a different binary weight than `a(n-1)`. The
OEIS entry states that the sequence is conjectured to be a permutation of the positive integers.

Conventions: the binary weight of `k` is the sum of its binary digits, `(Nat.digits 2 k).sum`;
sharing a factor is `1 < Nat.gcd`. For `n > 2` the previous term `p ≥ 2`, and `p (2^j + 1)` for
large `j` is admissible (its weight is twice that of `p`), so the set of candidates is nonempty and
the next term is taken as its `sInf`. `terms k` lists the first `k + 2` terms, newest first. A
permutation of the positive integers is stated as `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a381420

/-- The binary weight of `k` (A000120). -/
def wt (k : ℕ) : ℕ := (Nat.digits 2 k).sum

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ 1 < Nat.gcd k (l.getD 0 0) ∧ wt k ≠ wt (l.getD 0 0)}

/-- The first `k + 2` terms of A381420, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [3, 1]
  | k + 1 => next (terms k) :: terms k

/-- A381420(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a381420
