import Mathlib

/-!
# OEIS A308727: digits of two contiguous terms sum to a square

Source: https://oeis.org/A308727
Credit: Sudharsan Rajendiran

A308727 is the lexicographically earliest sequence of distinct positive integers, starting with a(1) = 1, such that
the digits of any two contiguous terms sum up to a square. Jean-Marc Falcoz and Eric Angelini (Jun 2019) conjecture that this sequence is a permutation of the positive
integers.

Conventions: offset 1. The sequence is built greedily: each new term is the least positive integer
not yet used that has the property with the previous term (the standard greedy rule; no
lookahead was needed for the listed data, which this reproduces). The digit sum of `x` is `(Nat.digits 10 x).sum`. `terms k` is the list
`[a(k+1), ..., a(1)]` (newest first). If no admissible value existed, `sInf` would return the junk
value 0, which would break the permutation claim.
-/

namespace OMA.S_oeis_a308727

/-- Decimal digit sum. -/
def ds (x : ℕ) : ℕ := (Nat.digits 10 x).sum

/-- The adjacency property between consecutive terms `x` and `m`. -/
def P (x m : ℕ) : Prop := IsSquare (ds x + ds m)

/-- The least positive integer not in `l` having the property with the newest term of `l`. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ P (l.headD 0) m}

/-- `terms k = [a(k+1), ..., a(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A308727(n) for `n ≥ 1` (the value at `n = 0` is a junk value). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

/-- Conjecture: A308727 is a permutation of the positive integers. -/
theorem main : Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a308727
