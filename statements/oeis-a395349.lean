import Mathlib

/-!
# A395349: Red queens on a square spiral

Source: https://oeis.org/A395349
-- Credit: @julianibarz

Statement:
Consider the square spiral with its cells numbered starting at 0, as in A308884 and A274641.
Two players, Black and Red, take turns. When it is Black's turn, he places a queen at the
smallest unoccupied cell not attacked by an existing Red queen, and when it is Red's turn,
she places a queen at the smallest unoccupied cell not attacked by an existing Black queen.
Sequence lists squares occupied by a Red queen.
Conjecture (Rahid Zaman, Nov 18 2026): a(n + 4) = a(n) + 8 * n + 38.

Conventions:
- Offset 0 (matching OEIS %O 0,1): a(0) = 9, a(1) = 15, a(2) = 21, a(3) = 31, a(4) = 47, ...
- The square spiral `spiral : ℕ → ℤ × ℤ` starts at 0 = (0, 0) and winds counterclockwise
  starting East: 1 = (1, 0), 2 = (1, 1), 3 = (0, 1), 4 = (-1, 1), ..., 8 = (1, -1), 9 = (2, -1),
  matching A308884 and A274641. All 8 dihedral orientations give the same queen-attack graph.
- Black moves first on each round n = 0, 1, 2, ..., followed by Red.
- A queen at p attacks q iff p and q lie on the same row, column, or diagonal. (Equivalently
  to chess line-of-sight, since no queen of one color can ever be placed on a line of an
  existing queen of the other color, so opposite-color queens never block each other.)
- Because the set of cells forbidden to Red grows monotonically and includes each placed Red
  queen, Red's placements are strictly increasing; thus listing Red's squares in placement order
  coincides with listing them in increasing order.
- The conjecture is stated for all n : ℕ (starting at n = 0, where a(4) = 47 = 9 + 0 + 38).
-/

namespace OMA.S_oeis_a395349

/-- Coordinates of cell `n` on the square spiral starting at `0 = (0, 0)` and winding
counterclockwise starting East: `1 = (1, 0)`, `2 = (1, 1)`, ..., `9 = (2, -1)`. -/
def spiral (n : ℕ) : ℤ × ℤ :=
  if n = 0 then (0, 0)
  else
    let k : ℕ := (Nat.sqrt n + 1) / 2
    let r : ℕ := n - (2 * k - 1) ^ 2
    let ki : ℤ := k
    let ri : ℤ := r
    if r < 2 * k then (ki, ri - ki + 1)
    else if r < 4 * k then (3 * ki - 1 - ri, ki)
    else if r < 6 * k then (-ki, 5 * ki - 1 - ri)
    else (ri - 7 * ki + 1, -ki)

/-- Two cells on the integer grid attack each other as queens iff they share a row,
column, or diagonal. -/
def queenAttacks (p q : ℤ × ℤ) : Prop :=
  p.1 = q.1 ∨ p.2 = q.2 ∨ p.1 - p.2 = q.1 - q.2 ∨ p.1 + p.2 = q.1 + q.2

instance : DecidableRel queenAttacks := fun p q =>
  inferInstanceAs (Decidable (p.1 = q.1 ∨ p.2 = q.2 ∨ p.1 - p.2 = q.1 - q.2 ∨ p.1 + p.2 = q.1 + q.2))

/-- Board state recording the sets of cells occupied by Black and Red queens. -/
structure GameState where
  black : Finset ℕ
  red : Finset ℕ

open Classical in
/-- Smallest cell not in `occupied` and not attacked by any queen in `enemy`. -/
noncomputable def nextCell (occupied enemy : Finset ℕ) : ℕ :=
  if h : ∃ c : ℕ, c ∉ occupied ∧ ∀ e ∈ enemy, ¬ queenAttacks (spiral c) (spiral e) then
    Nat.find h
  else 0

/-- Black places a queen at the smallest unoccupied cell not attacked by any existing Red queen. -/
noncomputable def blackMove (s : GameState) : ℕ :=
  nextCell (s.black ∪ s.red) s.red

/-- Board state after Black's move from `s`. -/
noncomputable def afterBlack (s : GameState) : GameState :=
  ⟨insert (blackMove s) s.black, s.red⟩

/-- Red places a queen at the smallest unoccupied cell not attacked by any existing Black queen. -/
noncomputable def redMove (s : GameState) : ℕ :=
  nextCell (s.black ∪ s.red) s.black

/-- Board state after Red's move from `s`. -/
noncomputable def afterRed (s : GameState) : GameState :=
  ⟨s.black, insert (redMove s) s.red⟩

/-- Board state after `n` complete rounds (Black moves, then Red moves). -/
noncomputable def state : ℕ → GameState
  | 0 => ⟨∅, ∅⟩
  | n + 1 => afterRed (afterBlack (state n))

/-- A395349(n): cell of Red's `n`-th queen (0-indexed), placed on round `n` after Black's move. -/
noncomputable def a (n : ℕ) : ℕ :=
  redMove (afterBlack (state n))

theorem main : ∀ n : ℕ, a (n + 4) = a n + 8 * n + 38 := by
  sorry

end OMA.S_oeis_a395349
