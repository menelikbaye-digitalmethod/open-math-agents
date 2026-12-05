import Mathlib

/-!
# OEIS A324480: distances of the numbers on the x-axis of the greedy spiral A274641

Source: https://oeis.org/A324480
Credit: Sudharsan Rajendiran

A274641 is the counterclockwise square spiral constructed by the greedy algorithm so that each row,
column and diagonal contains distinct numbers, starting with 0: the cells are visited along the
spiral starting at the origin and going east, then north, west, south, ..., and each cell receives
the least nonnegative integer not already present in its row, its column or either of its two
diagonals. A324480(n) is the distance from the origin of the number `n` on the x-axis, or -1 if `n`
never appears on the x-axis. The entry conjectures that every nonnegative number appears on the
x-axis exactly once; this is what we state.

Conventions: cell `k` (counting from 0) of the spiral is `pos k : ℤ × ℤ`; run `r` of the spiral
has length `r / 2 + 1` in direction east, north, west, south for `r % 4 = 0, 1, 2, 3`. The x-axis
is the set of cells `(x, 0)`, `x : ℤ` (both sides of the origin). Diagonals are the lines
`x - y = const` and `x + y = const`.
-/

namespace OMA.S_oeis_a324480

/-- The direction of the `r`-th run of the spiral: east, north, west, south, cyclically. -/
def dir (r : ℕ) : ℤ × ℤ :=
  if r % 4 = 0 then (1, 0) else if r % 4 = 1 then (0, 1) else if r % 4 = 2 then (-1, 0) else (0, -1)

/-- The moves of the first `R` runs; run `r` has length `r / 2 + 1`. -/
def moves (R : ℕ) : List (ℤ × ℤ) :=
  (List.range R).flatMap fun r => List.replicate (r / 2 + 1) (dir r)

/-- The cell of the `k`-th term of the spiral (counting from `0`). -/
def pos (k : ℕ) : ℤ × ℤ := ((moves (2 * k + 2)).take k).sum

/-- Two cells lie in the same row, column or diagonal. -/
def SameLine (p q : ℤ × ℤ) : Prop :=
  p.1 = q.1 ∨ p.2 = q.2 ∨ p.1 - p.2 = q.1 - q.2 ∨ p.1 + p.2 = q.1 + q.2

/-- The greedy entry of the next cell after the list `L` of placed entries: the least
nonnegative integer not present in an earlier cell of the same row, column or diagonal. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | ∀ j < L.length, SameLine (pos j) (pos L.length) → L.getD j 0 ≠ m}

/-- The list of the first `n` entries of A274641. -/
noncomputable def tab : ℕ → List ℕ
  | 0 => []
  | n + 1 => tab n ++ [next (tab n)]

/-- A274641(k): the entry of cell `k` of the spiral. -/
noncomputable def val (k : ℕ) : ℕ := (tab (k + 1)).getD k 0

/-- Every nonnegative number appears on the x-axis of the spiral exactly once. -/
theorem main : ∀ m : ℕ, ∃! x : ℤ, ∃ k : ℕ, pos k = (x, 0) ∧ val k = m := by
  sorry

end OMA.S_oeis_a324480
