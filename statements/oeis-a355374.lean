import Mathlib

/-!
# OEIS A355374: number of proper divisors equals the binary weight of the previous term

Source: https://oeis.org/A355374
Credit: Sudharsan Rajendiran

A355374: `a(1) = 1`; for `n > 1`, `a(n)` is the smallest positive number that has not yet appeared
such that the number of proper divisors of `a(n)` equals the number of 1-bits in the binary
expansion of `a(n-1)`. The sequence is conjectured to be a permutation of the positive integers
(Scott R. Shannon, Jun 2022); this is what we state. (The list of fixed points among the first 700
terms is an observation, not part of the statement.)

Conventions: the proper divisors of `m` are the divisors less than `m` (`Nat.properDivisors`, so
`1` has none); the number of 1-bits of `x` is the sum of its binary digits `(Nat.digits 2 x).sum`.
`terms k = [a(k+1), ..., a(1)]` (newest first) and `next l` is the least positive `m` not in `l`
with the required property relative to the head of `l` (as an `sInf`; such `m` exists, e.g. a
large power of a prime). The permutation claim is `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`
(offset 1; `a 0` is a junk value).
-/

namespace OMA.S_oeis_a355374

/-- The next term given the previous terms `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m | 0 < m ∧ m ∉ l ∧ (Nat.properDivisors m).card = (Nat.digits 2 (l.headD 0)).sum}

/-- `terms k = [a(k+1), ..., a(2), a(1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A355374(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a355374
