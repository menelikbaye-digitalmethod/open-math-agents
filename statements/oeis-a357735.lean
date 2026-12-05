import Mathlib

/-!
# OEIS A357735: Least unused k other than the partial sum s(n) with gcd(k, s(n)) > 1

Source: https://oeis.org/A357735
Credit: Sudharsan Rajendiran

A357735 (offset 1): `a(1) = 1`, `a(2) = 2`; thereafter `a(n+1)` is the least `k ≠ s(n)` which
has not occurred earlier, such that `gcd(k, s(n)) > 1`, where `s(n) = a(1) + ... + a(n)` is the
n-th partial sum. The OEIS entry states that the sequence is conjectured to be a permutation of
the positive integers.

Conventions: `k` ranges over positive integers. The partial sum of the earlier terms `l` is
`l.sum`; it is at least 3, so the set of admissible candidates is nonempty (it contains all large
multiples of `s(n)`), and the next term is taken as its `sInf`. `terms k` lists the first `k + 2`
terms, newest first. A permutation of the positive integers is stated as
`Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a357735

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ k ≠ l.sum ∧ 1 < Nat.gcd k l.sum}

/-- The first `k + 2` terms of A357735, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A357735(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a357735
