import Mathlib

/-!
# OEIS A372128: earliest sequence with a(2n+1) = a(2n) OR a(n)

Source: https://oeis.org/A372128
Credit: Sudharsan Rajendiran

A372128 is the lexicographically earliest sequence of distinct positive integers such that for any
`n > 0`, `a(2n+1) = a(2n) OR a(n)` (bitwise OR). Rémy Sigrist (Apr 2024) conjectures that this
sequence is a permutation of the positive integers.

Conventions: offset 1. Since `a(2n+1)` is forced by `a(2n)` and `a(n)`, the sequence is built by
the greedy rule: `a(1) = 1`, and for `m ≥ 1`, `a(2m)` is the least positive integer `v` not used
so far such that `v ||| a(m)` is also unused and differs from `v`; then `a(2m+1) = v ||| a(m)`.
(A large power of two is always admissible, so the greedy choice never leads to a dead end and gives
the lexicographically earliest sequence; this reproduces the listed data.) `terms k` is the list
`[a(2k+1), a(2k), ..., a(1)]` (newest first). Bitwise OR on `ℕ` is `|||`.
-/

namespace OMA.S_oeis_a372128

/-- Given `l = [a(2m-1), ..., a(1)]` and `x = a(m)`, the least admissible value of `a(2m)`. -/
noncomputable def pick (l : List ℕ) (x : ℕ) : ℕ :=
  sInf {v : ℕ | 0 < v ∧ v ∉ l ∧ (v ||| x) ∉ l ∧ (v ||| x) ≠ v}

/-- `terms k = [a(2k+1), a(2k), ..., a(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 =>
    let l := terms k
    let x := l.reverse.getD k 0
    let v := pick l x
    (v ||| x) :: v :: l

/-- A372128(n) for `n ≥ 1` (the value at `n = 0` is a junk value). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

/-- Conjecture: A372128 is a permutation of the positive integers. -/
theorem main : Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a372128
