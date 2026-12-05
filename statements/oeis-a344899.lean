import Mathlib

/-!
# OEIS A344899: edges of the line arrangement of a regular polygon, odd case

Source: https://oeis.org/A344899
`a(n)` (offset 1, terms 0, 1, 3, 8, 30, 78, 189, 320, 684, ...) is the number of polygon edges
formed when every pair of vertices of a regular `n`-gon is joined by an infinite line; the
infinite edges between the outer regions are not counted (entry examples for `n = 3, 5`).
Conjecture (Scott R. Shannon, Jun 02 2021): for odd `n`,
`a(n) = (n^4 - 7*n^3 + 17*n^2 - 11*n)/4 = (n-1)*n*(n^2-6*n+11)/4`.
The entry records that this formula was since proved by Alexander Sidorenko
(N. J. A. Sloane, Sep 12 2021); it is stated here as the entry's conjecture.

Conventions. The `n`-gon has vertices `exp(2πik/n)`, `k = 0, …, n-1`, in `ℂ` viewed as the real
plane; the count does not depend on the position or size of the polygon. The lines are the real
affine spans of pairs of distinct vertices (no three vertices are collinear, so distinct pairs give
distinct lines). The nodes of the arrangement are the vertices together with every point lying on
two distinct lines, inside or outside the polygon (for `n ≥ 3`, the intersection points counted by
A146212). An edge is a closed segment `[p, q]` between two distinct nodes on a common line with no
node in the open segment `(p, q)`: these are the bounded edges of the arrangement, and the rays
going to infinity are not edges. Edges are counted as sets of points, each segment once, and there
are finitely many, so `Set.ncard` gives their number. This is the count `∑_L (#nodes on L - 1)`
over the lines, which for `n ≥ 3` equals `A344857(n) + A146212(n) - 1` by Euler's formula, as
the entry notes (A146212 has offset 3); it reproduces all 44 listed terms `a(1), …, a(44)`
(numerical computation). The vertices are included as nodes so that `a(2) = 1`; for `n ≥ 3` each
vertex lies on two lines anyway. The formula is stated in `ℚ`, and `n` odd includes `n = 1`, where
both sides are `0`.

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a344899

/-- The `k`-th vertex `exp(2πik/n)` of the regular `n`-gon inscribed in the unit circle. -/
noncomputable def vertex (n : ℕ) (k : Fin n) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((k : ℕ) : ℂ) / (n : ℂ))

/-- The infinite lines through pairs of distinct vertices. -/
def lines (n : ℕ) : Set (AffineSubspace ℝ ℂ) :=
  {L | ∃ i j : Fin n, i ≠ j ∧ L = affineSpan ℝ {vertex n i, vertex n j}}

/-- The nodes: the vertices and every point on two distinct lines. -/
def nodes (n : ℕ) : Set ℂ :=
  Set.range (vertex n) ∪
    {z | ∃ L₁ ∈ lines n, ∃ L₂ ∈ lines n, L₁ ≠ L₂ ∧ z ∈ L₁ ∧ z ∈ L₂}

/-- The bounded edges: segments between two nodes on a common line with no node strictly
between them. -/
def edges (n : ℕ) : Set (Set ℂ) :=
  {s | ∃ p ∈ nodes n, ∃ q ∈ nodes n, p ≠ q ∧ (∃ L ∈ lines n, p ∈ L ∧ q ∈ L) ∧
    (∀ z ∈ nodes n, z ∉ openSegment ℝ p q) ∧ s = segment ℝ p q}

/-- A344899: the number of polygon edges in the arrangement. -/
noncomputable def a (n : ℕ) : ℕ := (edges n).ncard

theorem main :
    ∀ n : ℕ, Odd n →
      (a n : ℚ) = ((n : ℚ) ^ 4 - 7 * (n : ℚ) ^ 3 + 17 * (n : ℚ) ^ 2 - 11 * (n : ℚ)) / 4 := by
  sorry

end OMA.S_oeis_a344899
