import Mathlib

/-!
# OEIS A305884: greedy squares, no two or more of which sum to a square

Source: https://oeis.org/A305884
Credit: Sudharsan Rajendiran

A305884 is the lexicographically first sequence of positive squares such that no two or more of its
terms (taken at distinct positions, so repeated values may be used as often as they occur) sum to a
square. Data: 1, 1, 1, 4, 16, 25, 25, 324, 841, 1849, 2601, 14884, ... (offset 1).
The entry conjectures that the only values appearing more than once are 1 and 25.
We state: 1 and 25 do appear more than once (`a 1 = a 2`, `a 6 = a 7`), and whenever `a i = a j`
with `1 ≤ i < j`, the common value is 1 or 25.

Conventions: the sequence is built greedily. Given the list `L` of earlier terms, the next term is
the least positive square `m` such that `T.sum + m` is not a square for every nonempty sub-multiset
`T` of `L` (sub-multisets of a multiset are taken with multiplicity, i.e. over distinct positions).
Greedy choice gives the lexicographically first sequence, since a condition that rejects a square
once keeps rejecting it later. `terms n` is the list of the first `n` terms and `a n` its last
element (`a 0 = 0` is junk). If no valid square existed, `sInf` would give 0; the data shows the
process continues.
-/

namespace OMA.S_oeis_a305884

/-- The least positive square `m` such that no nonempty sub-multiset of `L` sums with `m` to a
square. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m | 0 < m ∧ IsSquare m ∧
    ∀ T ∈ (L : Multiset ℕ).powerset, T ≠ 0 → ¬ IsSquare (T.sum + m)}

/-- The list of the first `n` terms. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | k + 1 => terms k ++ [next (terms k)]

/-- A305884(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getLastD 0

theorem main :
    a 1 = a 2 ∧ a 6 = a 7 ∧
      ∀ i j : ℕ, 1 ≤ i → i < j → a i = a j → a i = 1 ∨ a i = 25 := by
  sorry

end OMA.S_oeis_a305884
