import Mathlib

/-!
# P-rook polynomial of a grid

Source: https://mathoverflow.net/questions/497283
Credit: @zarnab222-dev

The source defines the rook polynomial of a polyomino, where two rooks attack when they lie in the
same row or column with a path of adjacent cells of the polyomino between them along that line, and
asserts for the grid shown in its figure:
r_P(T) = 1 + 39T + 573T^2 + 4036T^3 + 14325T^4 + 24375T^5 + 15625T^6.
This states that claim: the list of the numbers r_0, r_1, ..., r_7 of k-element sets of pairwise
non-attacking cells is [1, 39, 573, 4036, 14325, 24375, 15625, 0].
The grid of the figure is the 8 x 8 square (rows and columns 0 to 7) with the four rectangular holes
rows 1-3 or 5-6 by columns 1-2 or 4-6 removed: its cells are those in row 0, 4 or 7 or in
column 0, 3 or 7, 39 cells in all. Two cells of a row are joined by a path of cells along the row
exactly when they lie in the same maximal run of consecutive cells of that row, so a cell is
labelled by its row run (row and first column of the run) and its column run (column and first row
of the run), and two cells attack exactly when they share a row run or a column run. Sets of cells
are enumerated as sublists of the cell list, deciding for each cell in turn whether it is taken.
-/

namespace OMA.S_mo_497283

/-- The cells of the grid of the figure. -/
def inBoard (r c : ℕ) : Bool :=
  r < 8 && c < 8 && (r == 0 || r == 4 || r == 7 || c == 0 || c == 3 || c == 7)

def cells : List (ℕ × ℕ) :=
  (List.range 8).flatMap (fun r => ((List.range 8).filter (fun c => inBoard r c)).map (fun c => (r, c)))

/-- First column of the run of consecutive cells of row `r` ending at column `c`. -/
def rowStart (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | c + 1 => if inBoard r c then rowStart r c else c + 1

/-- First row of the run of consecutive cells of column `c` ending at row `r`. -/
def colStart (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => if inBoard r c then colStart c r else r + 1

/-- The row run and the column run of a cell, encoded as natural numbers. -/
def runs (p : ℕ × ℕ) : ℕ × ℕ := (8 * p.1 + rowStart p.1 p.2, 8 * p.2 + colStart p.2 p.1)

/-- `rookList rest chosen` lists, for k = 0, ..., 7, the number of ways to take k further cells from
`rest` (given by their runs) so that no two taken cells, nor a taken cell and a cell of `chosen`,
share a row run or a column run. -/
def rookList : List (ℕ × ℕ) → List (ℕ × ℕ) → List ℕ
  | [], _ => [1, 0, 0, 0, 0, 0, 0, 0]
  | c :: rest, chosen =>
    List.zipWith (· + ·) (rookList rest chosen)
      (if chosen.all (fun d => c.1 != d.1 && c.2 != d.2) then
        0 :: (rookList rest (c :: chosen)).take 7
      else [0, 0, 0, 0, 0, 0, 0, 0])

theorem main : rookList (cells.map runs) [] = [1, 39, 573, 4036, 14325, 24375, 15625, 0] := by
  sorry

end OMA.S_mo_497283
