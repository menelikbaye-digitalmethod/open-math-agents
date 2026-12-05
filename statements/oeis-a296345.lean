import Mathlib

/-!
# OEIS A296345: spoke of the hexagonal spiral A274820 with slope 120 degrees

Source: https://oeis.org/A296345
Credit: Sudharsan Rajendiran

A274820 is the spiral on the nodes of the triangular net (equivalently, cells of the hexagonal grid)
in which each term is the least nonnegative integer such that no line (diagonal) contains a
repeated term. A296345 lists the numbers on the spoke through the center with slope 120 degrees, and
the entry conjectures that A296345 and A296348 (the opposite spoke, slope 300 degrees) together are a
permutation of the nonnegative numbers. Both start with the central term `0`, so the claim is that
the full line through the center carrying these two spokes contains every nonnegative integer
exactly once. We state: for every `m : ℕ` there is exactly one spiral index `i` whose cell lies on
that line and carries the value `m`.

Conventions: cells are axial coordinates `(q, r) : ℤ × ℤ` with the six unit steps
`E = (1, 0)`, `NE = (0, 1)`, `NW = (-1, 1)`, `W = (-1, 0)`, `SW = (0, -1)`, `SE = (1, -1)`. The three
lines through a cell are those of constant `r`, constant `q` and constant `q + r`. The spiral
(matching the illustration in A274820) puts term `0` at the origin and term `1` at `E`, then runs
counterclockwise: after ring `k - 1` it steps `E` once and traces ring `k` by the steps
`NE^(k-1), NW^k, W^k, SW^k, SE^k, E^k`. Indices start at `0`. With these conventions the spiral
reproduces the data of A274820, A296345 is the ray in the NW direction `t * (-1, 1)`, and A296348 the opposite SE direction, and the spoke pair is the line `q + r = 0` (spanned by `NW = (-1, 1)`).
-/

namespace OMA.S_oeis_a296345

/-- The steps of ring `k ≥ 1` of the spiral, followed by the step `E` into ring `k + 1`. -/
def ringMoves (k : ℕ) : List (ℤ × ℤ) :=
  List.replicate (k - 1) (0, 1) ++ List.replicate k (-1, 1) ++ List.replicate k (-1, 0) ++
    List.replicate k (0, -1) ++ List.replicate k (1, -1) ++ List.replicate k (1, 0) ++ [(1, 0)]

/-- All spiral steps from the center through ring `K` (the step from term `n` to term `n + 1` is
entry `n`; ring `k` has `6k` steps, so this list has more than `K` entries). -/
def moves (K : ℕ) : List (ℤ × ℤ) :=
  (1, 0) :: (List.range K).flatMap (fun k => ringMoves (k + 1))

/-- The cell of the `n`-th term of the spiral (term `0` at the origin). -/
def pos (n : ℕ) : ℤ × ℤ :=
  ((moves n).take n).sum

/-- Two cells lie on a common line of the triangular net. -/
def Collinear (c d : ℤ × ℤ) : Prop :=
  c.2 = d.2 ∨ c.1 = d.1 ∨ c.1 + c.2 = d.1 + d.2

/-- The first `n` terms of A274820: each new term is the least nonnegative integer different from
every earlier term lying on a common line with it. -/
noncomputable def tab : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    tab n ++ [sInf {m : ℕ | ∀ j < n, Collinear (pos j) (pos n) → (tab n).getD j 0 ≠ m}]

/-- A274820(n). -/
noncomputable def a (n : ℕ) : ℕ :=
  (tab (n + 1)).getD n 0

theorem main : ∀ m : ℕ, ∃! i : ℕ, (pos i).1 + (pos i).2 = 0 ∧ a i = m := by
  sorry

end OMA.S_oeis_a296345
