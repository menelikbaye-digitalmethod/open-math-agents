import Mathlib

/-!
# OEIS A358175: least unused number sharing a factor with the running sum of aliquot parts

Source: https://oeis.org/A358175
Credit: Sudharsan Rajendiran

A358175 (offset 1): `a(1) = 1`, `a(2) = 2`, `a(3) = 3`; for `n > 3`, `a(n)` is the smallest positive
number not occurring earlier that shares a factor with `Sum_{k=1..n-1} A001065(a(k))`, where
`A001065(m)` is the sum of the proper divisors of `m`. The entry conjectures that the sequence is a
permutation of the positive integers.

Conventions: `terms k` is the list `[a(k+3), ..., a(2), a(1)]` (newest first); the next term is
`sInf {m | 0 < m ∧ m ∉ l ∧ 1 < gcd m S}` where `S` is the sum of `A001065` over the list `l`
(sharing a factor means `gcd > 1`). Since `A001065(2) + A001065(3) = 2`, always `S ≥ 2`, so the
set contains all unused multiples of `S` and is nonempty. `a n` for `n ≥ 1` is the element at
position `n - 1` of the reversed list `terms (n - 1)`; the value at `0` is junk and the conjecture
concerns `n ≥ 1` only.
-/

namespace OMA.S_oeis_a358175

/-- A001065(m): the sum of the proper divisors of `m`. -/
def aliquot (m : ℕ) : ℕ := ∑ d ∈ m.properDivisors, d

/-- The next term after the list `l` of previous terms (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.map aliquot).sum}

/-- `terms k = [a(k+3), ..., a(2), a(1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [3, 2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A358175(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a358175
