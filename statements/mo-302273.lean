import Mathlib

/-!
# Permutation statistics in multiple rows

The `2N` numbers `0, ..., 2N-1` are placed in a table with two rows and `N` columns (a
permutation of them, read row by row: the first `N` entries form the first row). A descent is a
pair of an entry and an entry of the next column that is smaller than it; an entry that is
larger than both entries of the next column is counted twice (so the example table
`[[2,1,5,7],[4,3,6,8]]` has `3` descents).

The question reports the difference between the numbers of such tables with an even and with an
odd number of descents as `2, 8, 144, 3200, 152320, 8672256, ...`. This formalizes the first
three values (`N = 1, 2, 3`), as the signed sum `sum (-1)^(descents)` over all tables. (The
numbers are `0, ..., 2N-1` instead of `1, ..., 2N`, which does not change any comparison.) The
later values and the question about the exponential generating function are not formalized.

Source: https://mathoverflow.net/questions/302273

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_302273

/-- Entry in row `r` (0 or 1), column `c` of the table read from the list `l` row by row. -/
def cell (N : ℕ) (l : List ℕ) (r c : ℕ) : ℕ := l.getD (r * N + c) 0

/-- Number of descents of the two-row table with `N` columns given by `l`: pairs of an entry in
column `i` and an entry in column `i + 1` (any row) where the first is larger. -/
def descents (N : ℕ) (l : List ℕ) : ℕ :=
  ∑ i ∈ Finset.range (N - 1), ∑ r ∈ Finset.range 2, ∑ r' ∈ Finset.range 2,
    if cell N l r' (i + 1) < cell N l r i then 1 else 0

/-- Tables with even minus tables with odd number of descents. -/
def signedSum (N : ℕ) : ℤ :=
  (((List.range (2 * N)).permutations').map (fun l => (-1 : ℤ) ^ descents N l)).sum

theorem main : signedSum 1 = 2 ∧ signedSum 2 = 8 ∧ signedSum 3 = 144 := by
  sorry

end OMA.S_mo_302273
