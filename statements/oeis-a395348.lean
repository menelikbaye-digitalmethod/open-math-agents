import Mathlib

/-!
# OEIS A395348: squares occupied by Black queens in the spiral queen game

Source: https://oeis.org/A395348
Credit: @max-otc

Black and Red alternately place queens on the counterclockwise square spiral (cells numbered from 0, Black moves first). Each player takes the smallest unoccupied cell not attacked by an existing queen of the opponent. a(n) is the n-th Black queen cell (offset 0).
Conjecture: a(n+4) = a(n) + 8*n + 34 for all n ≥ 2.
Conventions: cell k is at pos k in ℤ×ℤ (cell 0 at the origin, cell 1 at (1,0), cell 2 at (1,1)); queens attack along rows, columns and both diagonals, with no blocking.
-/

namespace OMA.S_oeis_a395348

/-- Displacement of the step from spiral cell k to cell k+1 (right, up, left, down; segment lengths 1,1,2,2,3,3,...). -/
def dirStep (k : ℕ) : ℤ × ℤ :=
  let r := Nat.sqrt k
  let j := if k < r * (r + 1) then 2 * r - 1 else 2 * r
  if j % 4 = 0 then (1, 0)
  else if j % 4 = 1 then (0, 1)
  else if j % 4 = 2 then (-1, 0)
  else (0, -1)

/-- Coordinates of spiral cell n. -/
def pos (n : ℕ) : ℤ × ℤ := ∑ k ∈ Finset.range n, dirStep k

/-- Cells c and q are on a common row, column or diagonal. -/
def attacks (c q : ℕ) : Prop :=
  (pos c).1 = (pos q).1 ∨ (pos c).2 = (pos q).2 ∨
  (pos c).1 + (pos c).2 = (pos q).1 + (pos q).2 ∨
  (pos c).1 - (pos c).2 = (pos q).1 - (pos q).2

/-- Smallest unoccupied cell not attacked by any queen of the opponent. -/
noncomputable def nextCell (own opp : List ℕ) : ℕ :=
  sInf {c | c ∉ own ∧ c ∉ opp ∧ ∀ q ∈ opp, ¬ attacks c q}

/-- Game state (Black cells, Red cells) after t moves; Black moves at even t. -/
noncomputable def game : ℕ → List ℕ × List ℕ
  | 0 => ([], [])
  | t + 1 =>
    if t % 2 = 0 then
      (nextCell (game t).1 (game t).2 :: (game t).1, (game t).2)
    else
      ((game t).1, nextCell (game t).2 (game t).1 :: (game t).2)

/-- The n-th Black queen cell (offset 0): Black's move number n, made at time 2n. -/
noncomputable def a (n : ℕ) : ℕ := nextCell (game (2 * n)).1 (game (2 * n)).2

theorem main : ∀ n : ℕ, 2 ≤ n → a (n + 4) = a n + 8 * n + 34 := by
  sorry

end OMA.S_oeis_a395348
