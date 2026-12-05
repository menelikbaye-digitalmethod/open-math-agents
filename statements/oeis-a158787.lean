import Mathlib

/-!
# OEIS A158787: a(n) = position of n in A076991

Source: https://oeis.org/A158787
Credit: Sudharsan Rajendiran

A076991 (offset 1): `a(1) = 1`, `a(2) = 2`, and `a(n)` is the smallest positive integer not
occurring earlier such that the sum of three successive terms is a square
(1, 2, 6, 8, 11, 17, 21, 26, 34, 4, ...). A158787(n) is the position of `n` in A076991. The entry
recalls the conjecture that A076991 is a permutation of the positive integers (which is what makes
A158787 well defined for every `n`). We state this conjecture.

Conventions: for `n ≥ 3` the condition is that `a(n-2) + a(n-1) + a(n)` is a perfect square
(`IsSquare` in `ℕ`). Earlier terms are kept as a list, newest first; the set in `sInf` is nonempty
(large `m` making the sum a square). The permutation property is
`Set.BijOn c {n | 1 ≤ n} {m | 1 ≤ m}` for the sequence `c` = A076991 (`c 0 = 0` is a placeholder).
-/

namespace OMA.S_oeis_a158787

/-- The term of A076991 following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ IsSquare (l.getD 1 0 + l.getD 0 0 + m)}

/-- The first `k + 2` terms of A076991, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A076991(n) for `n ≥ 1` (`c 0 = 0` is a placeholder outside the offset). -/
noncomputable def c (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn c {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a158787
