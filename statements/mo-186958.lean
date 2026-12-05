import Mathlib

/-!
# Counting a Modified Class of Standard Young Tableau

Source: https://mathoverflow.net/questions/186958
Credit: @zarnab222-dev

The source adds a box at the right end of row r of the diagram of a partition lambda and counts the
almost standard tableaux: fillings by 1, ..., |lambda| + 1 increasing along rows and down columns
on lambda, with the added box only required to exceed the box to its left. For lambda = (4,3,2,1)
and r = 2 it asserts: There are a total of 1850 such tableaux. Compare this to the number of SYT of
shape (4,4,3,2,1) which is 1320. This states both counts; the shape with 1320 standard tableaux is
lambda with the box added, (4,4,2,1), which is the shape the source means (the shape (4,4,3,2,1)
has 14 cells and 48048 standard tableaux), so the second count is stated for (4,4,2,1).
Conventions: rows are indexed from 0 (so the source row r = 2 is row 1 here) and shapes are lists
of row lengths. A valid filling by 1, ..., m is built up by removing, at each step, the box holding
the largest remaining entry, which must be a box that no remaining box is required to exceed; the
functions below count these removal sequences. For standard tableaux such a box is a corner of the
current shape; for the almost standard ones the added box can be removed at any time, and while it
is present the end box of row r cannot be removed (the rest of row r then stays intact).
-/

namespace OMA.S_mo_186958

/-- Whether row `i` of the shape `rows` ends in a corner box. -/
def corner (rows : List ℕ) (i : ℕ) : Bool := 0 < rows.getD i 0 && rows.getD (i + 1) 0 < rows.getD i 0

/-- The shape with the last box of row `i` removed. -/
def removeBox (rows : List ℕ) (i : ℕ) : List ℕ := rows.set i (rows.getD i 0 - 1)

/-- Number of standard Young tableaux of shape `rows` with `m` boxes. -/
def sytCount : ℕ → List ℕ → ℕ
  | 0, _ => 1
  | m + 1, rows =>
    (((List.range rows.length).filter (fun i => corner rows i)).map
      (fun i => sytCount m (removeBox rows i))).sum

/-- Number of almost standard tableaux at row `r` with `m` boxes in all: the shape `rows` plus, when
`e` is true, the added box at the end of row `r`. -/
def almostCount (r : ℕ) : ℕ → List ℕ → Bool → ℕ
  | 0, _, _ => 1
  | m + 1, rows, e =>
    (if e then almostCount r m rows false else 0) +
    (((List.range rows.length).filter (fun i => corner rows i && !(e && i == r))).map
      (fun i => almostCount r m (removeBox rows i) e)).sum

theorem main : almostCount 1 11 [4, 3, 2, 1] true = 1850 ∧ sytCount 11 [4, 4, 2, 1] = 1320 := by
  sorry

end OMA.S_mo_186958
