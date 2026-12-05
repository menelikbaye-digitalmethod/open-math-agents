import Mathlib

/-!
# OEIS A275603: concatenation of a(n) and |a(n)-a(n+1)| is prime

Source: https://oeis.org/A275603
Credit: Sudharsan Rajendiran

A275603 is the lexicographically first sequence of distinct positive integers, starting with a(1) = 1, such that the
concatenation of a(n) and |a(n) - a(n+1)| is prime for every n. Eric Angelini and Jean-Marc Falcoz (Nov 2016) conjecture that this sequence is a permutation of the positive
integers.

Conventions: offset 1. The sequence is built greedily: each new term is the least positive integer
not yet used that has the property with the previous term (the entry describes this rule; no
lookahead was needed for the listed data, which this reproduces). The decimal concatenation of `x` and `d ≥ 1` is `x * 10 ^ (Nat.digits 10 d).length + d` (here
`d ≥ 1` since terms are distinct). `terms k` is the list
`[a(k+1), ..., a(1)]` (newest first). If no admissible value existed, `sInf` would return the junk
value 0, which would break the permutation claim.
-/

namespace OMA.S_oeis_a275603

/-- Decimal concatenation of `x` and `d` (for `d ≥ 1`). -/
def concat (x d : ℕ) : ℕ := x * 10 ^ (Nat.digits 10 d).length + d

/-- The adjacency property between consecutive terms `x` and `m`. -/
def P (x m : ℕ) : Prop := (concat x (Int.natAbs ((x : ℤ) - m))).Prime

/-- The least positive integer not in `l` having the property with the newest term of `l`. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ P (l.headD 0) m}

/-- `terms k = [a(k+1), ..., a(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A275603(n) for `n ≥ 1` (the value at `n = 0` is a junk value). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

/-- Conjecture: A275603 is a permutation of the positive integers. -/
theorem main : Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a275603
