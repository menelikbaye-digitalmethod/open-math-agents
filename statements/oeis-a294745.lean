import Mathlib

/-!
# OEIS A294745: Lexicographically first sequence of distinct positive integers whose successive differences are distinct triangular numbers

Source: https://oeis.org/A294745
Credit: Sudharsan Rajendiran

A294745 (offset 1): `a(1) = 1`; for `n > 1`, `a(n)` is the smallest unused positive integer such
that `|a(n) - a(n-1)|` is a triangular number that has not already been used as the absolute
difference of two successive terms. The OEIS entry conjectures that this sequence is a permutation
of the positive integers.

Conventions: `terms k` lists the first `k + 1` terms, newest first; the differences used so far are
read off the list itself as `Nat.dist` of adjacent entries. A triangular number is `j * (j + 1) / 2`
for some `j` (the value `0` never occurs, since the new term is unused and hence differs from the
previous one). The set of admissible values is always nonempty (previous term plus a large unused
triangular number), and the next term is its `sInf`. `a 0 = 0` is a placeholder outside the
offset. A permutation of the positive integers is stated as
`Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a294745

/-- `d` is a triangular number `j * (j + 1) / 2`. -/
def IsTri (d : ℕ) : Prop := ∃ j : ℕ, d = j * (j + 1) / 2

/-- The absolute differences of successive terms of `l`. -/
def diffs (l : List ℕ) : List ℕ := (l.zip l.tail).map fun p => Nat.dist p.1 p.2

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ IsTri (Nat.dist m (l.headD 0)) ∧
    Nat.dist m (l.headD 0) ∉ diffs l}

/-- The first `k + 1` terms of A294745, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A294745(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a294745
