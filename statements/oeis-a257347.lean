import Mathlib

/-!
# OEIS A257347: 1 followed by the numbers successively added to the four arms of a coprime spiral

Source: https://oeis.org/A257347
Credit: Sudharsan Rajendiran

A257347 (offset 1) is 1 followed by the numbers successively added to the four arms of the spirals
in A257329, A257330, A257331, A257332. Construction (from A257329): place 2, 3, 5, 7 clockwise
around a grid point and divide the grid into four spiral arms; extend the arms one step at a time,
in rotation (the 2 arm, the 3 arm, the 5 arm, the 7 arm, the 2 arm, ...); the next term of an arm
is the smallest number such that each cell of the grid is relatively prime to its eight neighbors,
and all terms of the grid are different. It is conjectured that A257347 is a permutation of the
natural numbers. Since 1 is its first term and the grid terms are distinct numbers `> 1`, we state
this as: every number `m >= 2` is eventually placed in the grid.

Conventions: cells are `(i, j) : ℤ × ℤ` (unit squares with lower-left corner `(i, j)`) around the
grid point `(0, 0)`. Ring `k` consists of the cells with `i ∈ {-k-1, k}` or `j ∈ {-k-1, k}`; each
arm takes `2k + 1` cells of ring `k`, so the `r`-th cell of an arm (from `0`) lies in ring
`k = Nat.sqrt r` at offset `o = r - k^2`. Arm `s` uses side `(s + k) % 4` of ring `k`, where the
sides, traversed clockwise, are: top `(-k + o, k)`, right `(k, k - 1 - o)`, bottom
`(k - 1 - o, -k - 1)`, left `(-k - 1, -k + o)`. The `t`-th placement (from `0`) goes to the arm
`s = (t + 3) % 4` at position `t / 4`, so the first four cells are `(-1, 0), (0, 0), (0, -1),
(-1, -1)`, clockwise. Each placed term is the least `m >= 2` not used before that is coprime to
every already placed term in a king-move neighbor cell (this also yields the initial 2, 3, 5, 7).
This reproduces all listed terms of A257329, A257330, A257331, A257332 and A257347.
-/

namespace OMA.S_oeis_a257347

/-- The `r`-th cell (from `0`) of the spiral arm `s`. -/
def armCell (s r : ℕ) : ℤ × ℤ :=
  let k : ℤ := Nat.sqrt r
  let o : ℤ := (r - Nat.sqrt r ^ 2 : ℕ)
  if (s + Nat.sqrt r) % 4 = 0 then (-k + o, k)
  else if (s + Nat.sqrt r) % 4 = 1 then (k, k - 1 - o)
  else if (s + Nat.sqrt r) % 4 = 2 then (k - 1 - o, -k - 1)
  else (-k - 1, -k + o)

/-- The cell of the `t`-th placement (from `0`). -/
def pos (t : ℕ) : ℤ × ℤ := armCell ((t + 3) % 4) (t / 4)

/-- Two cells are among each other's eight neighbors (king-move distance `1`). -/
def Adj (p q : ℤ × ℤ) : Prop := max (p.1 - q.1).natAbs (p.2 - q.2).natAbs = 1

/-- The next term after the list `L` of placed terms. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 2 ≤ m ∧ m ∉ L ∧
    ∀ j < L.length, Adj (pos j) (pos L.length) → Nat.Coprime m (L.getD j 0)}

/-- The list of the first `n` placed terms; A257347(t + 2) = (tab (t + 1)).getLast. -/
noncomputable def tab : ℕ → List ℕ
  | 0 => []
  | n + 1 => tab n ++ [next (tab n)]

theorem main : ∀ m : ℕ, 2 ≤ m → ∃ n : ℕ, m ∈ tab n := by
  sorry

end OMA.S_oeis_a257347
