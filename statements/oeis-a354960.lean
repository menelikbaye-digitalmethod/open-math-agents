import Mathlib

/-!
# OEIS A354960: least unused multiple of the number of proper divisors of the previous term

Source: https://oeis.org/A354960
Credit: Sudharsan Rajendiran

A354960 (offset 1): `a(1) = 1`, `a(2) = 2`; for `n > 2`, `a(n)` is the smallest positive number not
occurring earlier that is a multiple of the number of proper divisors of `a(n-1)`
(1, 2, 3, 4, 6, 9, 8, 12, 5, 7, ...). The entry conjectures that the sequence is a permutation of
the positive integers. We state this conjecture.

Conventions: the proper divisors of `x` are the divisors less than `x` (A032741), i.e.
`Nat.properDivisors`; for `x ≥ 2` their number is at least 1, so the set in `sInf` is nonempty.
Earlier terms are kept as a list, newest first. The permutation property is
`Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`; `a 0 = 0` is a placeholder outside the offset.
-/

namespace OMA.S_oeis_a354960

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ (l.headD 0).properDivisors.card ∣ m}

/-- The first `k + 2` terms of A354960, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A354960(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a354960
