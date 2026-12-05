import Mathlib

/-!
# The drawn diagonals divide the $N\times N$ board into $K$ regions. For each $N$, determine the smallest and the largest possible values of $K$

Source: https://mathoverflow.net/questions/335721 (nonuser, 8 July 2019)
Credit: @sobrien032

Question (MathOverflow 335721, nonuser, 2019): "Let $N$ be a positive integer. In each of the
$N^2$ unit squares of an $N\times N$ board, one of the two diagonals is drawn. The drawn diagonals
divide the $N\times N$ board into $K$ regions. For each $N$, determine the smallest and the
largest possible values of $K$." The asker shows that the smallest value is $2N$ and writes "the
answer is $K_{\max} = \Big[{(N+1)^2 +1\over 2}\Big]$". The square brackets denote the integer
part: for odd `N` the fraction is not an integer, as Todd Trimble remarks in a comment.

`main` states this answer. For every positive integer `N`, the least possible value of `K` is
`2 * N` and the greatest is `((N + 1) ^ 2 + 1) / 2`. The division is natural-number division,
which is the integer part. Both are stated with `IsLeast` and `IsGreatest` on the set of values
of `K` over all ways of drawing the diagonals, so each value is attained and is a bound.

Definitions and conventions:
* The board is `[0, N] × [0, N]`, and the unit square `(i, j) : Fin N × Fin N` is
  `[i, i + 1] × [j, j + 1]`. A way of drawing the diagonals is a map `d : Fin N × Fin N → Bool`.
  `d (i, j) = true` draws the rising diagonal from `(i, j)` to `(i + 1, j + 1)`, and
  `d (i, j) = false` the falling diagonal from `(i + 1, j)` to `(i, j + 1)`. All `2 ^ (N ^ 2)`
  maps are allowed.
* The diagonal drawn in a unit square cuts it into two right triangles. The lower one (`false`)
  contains the bottom side of the square and the upper one (`true`) contains its top side, so the
  board is cut into the `2 * N ^ 2` triangles `Fin N × Fin N × Bool`. Each triangle has one
  horizontal and one vertical side on the grid lines; its third side is the drawn diagonal.
  `hSide t` is the left endpoint of the horizontal side of `t`, and `vSide d t` is the lower
  endpoint of its vertical side. With a rising diagonal the lower triangle is the lower-right one
  (vertical side on `x = i + 1`) and the upper triangle is the upper-left one (on `x = i`). With
  a falling diagonal the lower triangle is the lower-left one and the upper triangle is the
  upper-right one.
* `regionGraph N d` joins two distinct triangles when they have a common horizontal or a common
  vertical unit side, that is, when they lie on the two sides of a grid edge inside the board.
  `numRegions N d`, the question's `K`, is the number of its connected components.
* Why these components are the regions. This is the dual graph of the triangulation, which Andreas
  Blass uses in a comment on the question. A region is a connected component of the board with
  the drawn diagonals removed. Grid edges meet the diagonals only at lattice points, so two
  triangles with a common grid edge lie in the same region: the open edge between them is not
  cut. The board off the diagonals is the union of the open triangles, the open grid edges and
  the lattice points that no drawn diagonal passes through. Such a lattice point is the
  right-angle corner of every triangle touching it, and these triangles are already linked
  through the grid edges at that point. Hence two triangles lie in the same region exactly when a
  chain of triangles, consecutive ones sharing a grid edge, joins them. Every region contains the
  interior of some triangle, so `K` is the number of components of `regionGraph N d`. The same
  number is the count `E - V + c` of bounded faces of the planar graph (board boundary and
  diagonals) in the question.
* Nothing mathematical is left out. The follow-up requests (why `K` cannot be smaller than `2N`,
  and how to get the upper bound from Euler's formula) ask for proofs of these two values.
-/

namespace OMA.S_mo_335721

/-- The left endpoint of the horizontal side of a triangle: the bottom side of its unit square
for the lower triangle (`false`), the top side for the upper triangle (`true`). -/
def hSide {N : ℕ} : Fin N × Fin N × Bool → ℕ × ℕ
  | (i, j, false) => ((i : ℕ), (j : ℕ))
  | (i, j, true) => ((i : ℕ), (j : ℕ) + 1)

/-- The lower endpoint of the vertical side of a triangle. A rising diagonal (`d (i, j) = true`)
leaves the right side `x = i + 1` to the lower triangle and the left side `x = i` to the upper
one; a falling diagonal does the opposite. -/
def vSide {N : ℕ} (d : Fin N × Fin N → Bool) : Fin N × Fin N × Bool → ℕ × ℕ
  | (i, j, false) => if d (i, j) then ((i : ℕ) + 1, (j : ℕ)) else ((i : ℕ), (j : ℕ))
  | (i, j, true) => if d (i, j) then ((i : ℕ), (j : ℕ)) else ((i : ℕ) + 1, (j : ℕ))

/-- Two distinct triangles are joined when they share a horizontal or a vertical unit side. -/
def regionGraph (N : ℕ) (d : Fin N × Fin N → Bool) : SimpleGraph (Fin N × Fin N × Bool) :=
  SimpleGraph.fromRel fun s t => hSide s = hSide t ∨ vSide d s = vSide d t

/-- `K`: the number of regions into which the diagonals drawn according to `d` divide the
`N × N` board. -/
noncomputable def numRegions (N : ℕ) (d : Fin N × Fin N → Bool) : ℕ :=
  Nat.card (regionGraph N d).ConnectedComponent

/-- For every positive integer `N`, the smallest possible number of regions is `2 N` and the
largest is the integer part of `((N + 1) ^ 2 + 1) / 2`. -/
theorem main : ∀ N : ℕ, 0 < N →
    IsLeast (Set.range (numRegions N)) (2 * N) ∧
      IsGreatest (Set.range (numRegions N)) (((N + 1) ^ 2 + 1) / 2) := by
  sorry

end OMA.S_mo_335721
