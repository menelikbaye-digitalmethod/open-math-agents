import Mathlib

/-!
# OEIS A330521: the digit sum of a(n) ends a(n+1)

Source: https://oeis.org/A330521
Credit: Sudharsan Rajendiran

A330521 is the lexicographically earliest sequence of distinct positive terms such that the
decimal expansion of a(n+1) ends with the decimal expansion of the digit sum of a(n), with
offset 1 and a(1) = 1. It is conjectured (in the OEIS entry) to be a permutation of the
positive integers.

Conventions: since infinitely many unused numbers end with any given digit string, the
lexicographically earliest sequence is produced greedily: each new term is the least positive
integer not used so far whose decimal string ends with the decimal string of the digit sum of
the previous term. `Nat.digits 10` lists digits least significant first, so ends with becomes
`List.IsPrefix` of the digit lists (digit sums of positive numbers are positive, so there are no
leading-zero issues). `terms k` is the list of the first `k + 1` terms, newest first, and
`a n` (for `n >= 1`) is its entry `n - 1` after reversal; `a 0` is junk (`0`). The permutation
conjecture is `Set.BijOn a {n | 1 <= n} {m | 1 <= m}`.
-/

namespace OMA.S_oeis_a330521

/-- The decimal digit sum. -/
def digitSum (x : ℕ) : ℕ := (Nat.digits 10 x).sum

/-- The next term after the list `l` of previous terms (newest first): the least positive `m`
not in `l` whose decimal string ends with the decimal string of the digit sum of the newest term. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ Nat.digits 10 (digitSum (l.headD 0)) <+: Nat.digits 10 m}

/-- The first `k + 1` terms, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A330521(n) for `n >= 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a330521
