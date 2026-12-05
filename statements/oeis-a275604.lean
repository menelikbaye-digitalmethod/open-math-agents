import Mathlib

/-!
# OEIS A275604: concatenation of a(n) and |a(n)-a(n+1)| is prime, all concatenations distinct

Source: https://oeis.org/A275604
Credit: Sudharsan Rajendiran

A275604 is the sequence of distinct positive integers, starting with `a(1) = 1`, such that the
concatenation of `a(n)` and `|a(n) - a(n+1)|` is prime and all such concatenations are different
from one another; it is always extended with the smallest integer not yet present that does not
lead to a contradiction. Eric Angelini and Jean-Marc Falcoz conjecture that this sequence is a
permutation of the positive integers (it is a variant of A275603 sharing its first 174 terms).

Conventions: offset 1. The sequence is built greedily: each new term `m` is the least positive
integer not yet used such that the concatenation of the previous term `x` and `|x - m|` is prime
and differs from all earlier concatenations (this reproduces the first 3000 terms of the b-file).
The decimal concatenation of `x` and `d ≥ 1` is `x * 10 ^ (Nat.digits 10 d).length + d` (here
`d ≥ 1` since terms are distinct). `terms k` is the list `[a(k+1), ..., a(1)]` (newest first). If
no admissible value existed, `sInf` would return the junk value 0, which would break the
permutation claim.
-/

namespace OMA.S_oeis_a275604

/-- Decimal concatenation of `x` and `d` (for `d ≥ 1`). -/
def concat (x d : ℕ) : ℕ := x * 10 ^ (Nat.digits 10 d).length + d

/-- The concatenation of `x` and `|x - m|`. -/
def link (x m : ℕ) : ℕ := concat x (Int.natAbs ((x : ℤ) - m))

/-- The concatenations already produced by the consecutive pairs of `l` (newest first). -/
def links (l : List ℕ) : List ℕ := (l.zip l.tail).map fun q => link q.2 q.1

/-- The least positive integer not in `l` whose link with the newest term of `l` is a new prime. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ (link (l.headD 0) m).Prime ∧ link (l.headD 0) m ∉ links l}

/-- `terms k = [a(k+1), ..., a(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A275604(n) for `n ≥ 1` (the value at `n = 0` is a junk value). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

/-- Conjecture: A275604 is a permutation of the positive integers. -/
theorem main : Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a275604
