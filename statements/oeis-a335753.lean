import Mathlib

/-!
# OEIS A335753: longest shortest corner tour in an n X n maze

Source: https://oeis.org/A335753
Credit: Sudharsan Rajendiran

A335753(n) (offset 2) is the maximal length of the shortest walk on any `n X n` maze that starts
in one corner and visits the other three corners. The maze is a 4-connected `n X n` grid of empty
cells and walls; the walk moves between adjacent empty cells (it may revisit cells); every corner
must be reachable (so no corner is a wall). Daniel Mathias conjectures that `a(n)` cannot exceed
`10 n^2 / 9`.

Conventions: cells are pairs `(i, j)` with `i, j < n`; a maze is given by its set `E` of empty
cells, which contains the four corners. A tour is a nonempty list of empty cells, consecutive
cells being orthogonally adjacent, whose first cell is a corner and which contains all four
corners; its length is the number of steps, `l.length - 1`. We read the walk as starting in any
one of the corners (a brute-force check shows that this and the fixed-corner reading both give
the listed values 3, 8, 15 for n = 2, 3, 4). The condition that every corner is reachable is
equivalent to the existence of a tour. Since `a(n)` is the maximum over mazes of the shortest
tour length, the conjecture `a(n) ≤ 10 n^2 / 9` says: every maze admitting a tour admits one of
length `L` with `9 L ≤ 10 n^2`.
-/

namespace OMA.S_oeis_a335753

/-- The four corner cells of the `n X n` grid. -/
def corners (n : ℕ) : List (ℕ × ℕ) := [(0, 0), (0, n - 1), (n - 1, 0), (n - 1, n - 1)]

/-- Orthogonal adjacency of grid cells. -/
def Adj (p q : ℕ × ℕ) : Prop :=
  (p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2)) ∨ (p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1))

/-- `E` is the set of empty cells of an `n X n` maze: cells of the grid, including all corners. -/
def IsMaze (n : ℕ) (E : Set (ℕ × ℕ)) : Prop :=
  (∀ p ∈ E, p.1 < n ∧ p.2 < n) ∧ ∀ c ∈ corners n, c ∈ E

/-- `l` is a walk through empty cells of `E` that starts in a corner and visits all corners. -/
def IsTour (n : ℕ) (E : Set (ℕ × ℕ)) (l : List (ℕ × ℕ)) : Prop :=
  (∃ c ∈ corners n, l.head? = some c) ∧ List.Chain' Adj l ∧ (∀ p ∈ l, p ∈ E) ∧
    ∀ c ∈ corners n, c ∈ l

/-- Mathias's conjecture: `a(n) ≤ 10 n^2 / 9`, i.e. every maze with reachable corners has a
corner tour with `L` steps where `9 L ≤ 10 n^2`. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n → ∀ E : Set (ℕ × ℕ), IsMaze n E → (∃ l, IsTour n E l) →
      ∃ l, IsTour n E l ∧ 9 * (l.length - 1) ≤ 10 * n ^ 2 := by
  sorry

end OMA.S_oeis_a335753
