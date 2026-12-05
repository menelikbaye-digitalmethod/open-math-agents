import Mathlib

/-!
# OEIS A300896: consecutive triple sums are Fibbinary numbers

Source: https://oeis.org/A300896
Credit: Sudharsan Rajendiran

A300896 is the lexicographically earliest sequence of distinct positive terms such that, for any
`n > 0`, `a(n) + a(n+1) + a(n+2)` is a Fibbinary number (A003714: no two adjacent 1s in binary).
Data: 1, 2, 5, 3, 8, 6, 4, 7, 9, 16, 11, 10, ... (offset 1).
Rémy Sigrist (Mar 2018) conjectures that the sequence is a permutation of the positive integers.

Conventions: `n` is Fibbinary iff `n &&& (n >>> 1) = 0`. Since there are arbitrarily large Fibbinary
numbers, every prefix extends, so the lexicographically earliest sequence is the greedy one:
`a(1) = 1`, `a(2) = 2`, and each later term is the least positive integer not used before that makes
the newest triple sum Fibbinary. `terms k` is the list `[a(1), ..., a(k+2)]` (oldest first), and
`a n = (terms n).getD (n - 1) 0` for `n ≥ 1` (`a 0` is junk). The permutation claim is stated as
`Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a300896

/-- Fibbinary numbers (A003714): no two adjacent 1s in the binary expansion. -/
def IsFibbinary (n : ℕ) : Prop := n &&& (n >>> 1) = 0

/-- The greedy next term after the list `l` (oldest first): the least positive integer not in `l`
such that the sum of the last two entries of `l` and it is Fibbinary. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m | 0 < m ∧ m ∉ l ∧ IsFibbinary (l.getD (l.length - 2) 0 + l.getLastD 0 + m)}

/-- `terms k = [a(1), ..., a(k+2)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1, 2]
  | k + 1 => terms k ++ [next (terms k)]

/-- A300896(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getD (n - 1) 0

theorem main : Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a300896
