import Mathlib

/-!
# OEIS A276036: numbers on the North-South axis of the greedy spiral A274640

Source: https://oeis.org/A276036
Credit: Sudharsan Rajendiran

A274640 (offset 0) is the counterclockwise square spiral constructed by the greedy algorithm so
that each row, column, and diagonal contains distinct numbers: the term at each new cell is the
least positive integer not already present in the same row, column, or diagonal (either
direction). A276036 lists the numbers on the North-South axis (the column through the starting
cell) in order of appearance. It is conjectured that A276036 is a permutation of the natural
numbers; `main` states that every positive integer appears exactly once on that axis.

Conventions: cells are `ℤ × ℤ`; term `0` is at the origin and the spiral moves east, north, west,
south, cyclically, with run `r` of length `r / 2 + 1` (cells `0, 1, 2, 3, ...` at `(0,0), (1,0),
(1,1), (0,1), (-1,1), ...`, matching A174344 and A274923). Two cells share a line when they agree
in the first coordinate, the second coordinate, the difference, or the sum of coordinates. The
North-South axis is the set of cells with first coordinate `0`; the order of appearance on it is
the spiral order, so the permutation claim is that each positive integer occurs at exactly one
spiral index on the axis.
-/

namespace OMA.S_oeis_a276036

/-- The direction of the `r`-th run of the spiral: east, north, west, south, cyclically. -/
def dir (r : ℕ) : ℤ × ℤ :=
  if r % 4 = 0 then (1, 0) else if r % 4 = 1 then (0, 1) else if r % 4 = 2 then (-1, 0) else (0, -1)

/-- The moves of the first `R` runs; run `r` has length `r / 2 + 1`. -/
def moves (R : ℕ) : List (ℤ × ℤ) :=
  (List.range R).flatMap fun r => List.replicate (r / 2 + 1) (dir r)

/-- The cell of the `k`-th term of the spiral (counting from `0`). -/
def pos (k : ℕ) : ℤ × ℤ := ((moves (2 * k + 2)).take k).sum

/-- Two cells lie in a common row, column, or diagonal. -/
def SameLine (c d : ℤ × ℤ) : Prop :=
  c.1 = d.1 ∨ c.2 = d.2 ∨ c.1 - c.2 = d.1 - d.2 ∨ c.1 + c.2 = d.1 + d.2

/-- The first `n` terms of A274640: each new term is the least positive integer different from
every earlier term lying in a common row, column, or diagonal with it. -/
noncomputable def tab : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    tab n ++ [sInf {m : ℕ | 0 < m ∧ ∀ j < n, SameLine (pos j) (pos n) → (tab n).getD j 0 ≠ m}]

/-- A274640(n). -/
noncomputable def a (n : ℕ) : ℕ :=
  (tab (n + 1)).getD n 0

/-- Every positive integer occurs exactly once on the North-South axis of A274640. -/
theorem main : ∀ m : ℕ, 0 < m → ∃! i : ℕ, (pos i).1 = 0 ∧ a i = m := by
  sorry

end OMA.S_oeis_a276036
