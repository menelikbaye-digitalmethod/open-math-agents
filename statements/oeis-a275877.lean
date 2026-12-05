import Mathlib

/-!
# OEIS A275877: numbers on the East-West axis of the greedy queens-type spiral A274640

Source: https://oeis.org/A275877
Credit: Sudharsan Rajendiran

A274640 is the counterclockwise square spiral constructed by the greedy algorithm so that each row,
column and diagonal contains distinct numbers: following the spiral from the center, each cell gets the
least positive integer not already present in its row, its column or either of its two diagonals.
A275877 lists the numbers on the East-West axis (the row through the center) of A274640 in order of
appearance along the spiral (data 1, 2, 3, 4, 5, 8, 6, 11, ...). It is conjectured to be a permutation of
the natural numbers. We state: every positive integer occurs exactly once on the East-West axis.

Conventions: the spiral starts at `(0, 0)`, goes 1 step east, 1 north, 2 west, 2 south, 3 east, 3 north,
..., (runs of length `r / 2 + 1` in direction east, north, west, south cyclically), so cell `k` (from 0)
is `pos k`, and the value there is A274640(k) (offset 0). The East-West axis is the set of cells with second
coordinate 0. Two cells lie on a common line when they share the first coordinate, the second coordinate,
the difference or the sum of the coordinates. All values are positive by construction.
-/

namespace OMA.S_oeis_a275877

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

/-- The next term after the list `L` of placed terms: the least positive integer not on a common line
with an earlier cell carrying it. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ ∀ j < L.length, SameLine (pos j) (pos L.length) → L.getD j 0 ≠ m}

/-- The list of the first `n` terms of A274640. -/
noncomputable def tab : ℕ → List ℕ
  | 0 => []
  | n + 1 => tab n ++ [next (tab n)]

/-- A274640(k): the value in cell `k` of the spiral. -/
noncomputable def v (k : ℕ) : ℕ := (tab (k + 1)).getD k 0

theorem main : ∀ m : ℕ, 0 < m → ∃! k : ℕ, (pos k).2 = 0 ∧ v k = m := by
  sorry

end OMA.S_oeis_a275877
