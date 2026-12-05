import Mathlib

/-!
# OEIS A372032: earliest distinct sequence with a(2n+1) = a(2n) XOR a(n)

Source: https://oeis.org/A372032
Credit: Sudharsan Rajendiran

A372032 is the lexicographically earliest sequence of distinct positive integers (offset 1) such that
a(2n+1) = a(2n) XOR a(n) for every n > 0 (bitwise XOR). The OEIS entry conjectures that it is a
permutation of the positive integers.

Conventions: a(1) = 1 is forced, and for each n >= 1 the value a(2n) is free while a(2n+1) is then
forced, so the lexicographically earliest sequence is built greedily: a(2n) is the least positive
integer m, not used so far, such that m XOR a(n) is positive, also unused and different from m,
and a(2n+1) = m XOR a(n). (Such an m always exists, so the greedy choice never gets stuck.)
`terms k` is the list of the first 2k + 1 terms, oldest first, and `a n` (for n >= 1) is its entry
n - 1; `a 0` is junk (0). The permutation conjecture is `Set.BijOn a {n | 1 <= n} {m | 1 <= m}`.
-/

namespace OMA.S_oeis_a372032

/-- The binary operation of the defining rule. -/
def op (x y : ℕ) : ℕ := x ^^^ y

/-- The greedy choice of a(2n) given the list `L` of the terms a(1), ..., a(2n-1) (oldest first). -/
noncomputable def choose (L : List ℕ) (n : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ 0 < op m (L.getD (n - 1) 0) ∧ op m (L.getD (n - 1) 0) ∉ L ∧
    op m (L.getD (n - 1) 0) ≠ m}

/-- The first 2k + 1 terms, oldest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 =>
    let L := terms k
    let m := choose L (k + 1)
    L ++ [m, op m (L.getD k 0)]

/-- A372032(n) for n >= 1. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a372032
