import Mathlib

/-!
# A137939: 6- and 7-fold interior intersections in a regular 30k-gon

Source: https://oeis.org/A137939
Credit: @prbuckley

The entry counts 5-way interior intersections in a regular 6n-gon. A comment
states a related conjecture, checked up to n = 210, for regular n-gons with
n = 30k: such a polygon has 5n interior points, other than the center, at
which 6 or 7 diagonals meet, and no interior point other than the center at
which more than 7 diagonals meet. If k is odd, exactly 6 diagonals meet at
each of 4n of those points and exactly 7 at each of n points; if k is even,
no interior point has exactly 6 diagonals through it, and exactly 7 diagonals
meet at each of 5n points (all interior, excluding the center).

Vertices are placed on the unit circle, so the center is the origin. A
diagonal is a segment joining two distinct non-adjacent vertices. Because
the vertices are concyclic, no three are collinear, so overlapping collinear
diagonals do not arise.
-/

namespace OMA.S_oeis_a137939

open Classical

/-- Vertices of the regular `n`-gon inscribed in the unit circle. -/
noncomputable def vertex (n k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * k / n)

/-- Two indices determine a diagonal of the regular `n`-gon if they are distinct
and not adjacent modulo `n`. We take `i < j < n` so each diagonal is listed once. -/
def isDiagonalEnds (n i j : ℕ) : Prop :=
  i < n ∧ j < n ∧ i < j ∧ i + 1 ≠ j ∧ ¬ (i = 0 ∧ j + 1 = n)

/-- The closed segment joining vertices `i` and `j`. -/
def diagonalSegment (n i j : ℕ) : Set ℂ :=
  segment ℝ (vertex n i) (vertex n j)

/-- Interior of the convex regular `n`-gon. -/
def gonInterior (n : ℕ) : Set ℂ :=
  interior (convexHull ℝ (Set.range fun k : Fin n => vertex n k.val))

/-- Number of diagonals whose segment contains `p`. -/
noncomputable def numDiagonalsThrough (n : ℕ) (p : ℂ) : ℕ :=
  ((Finset.range n ×ˢ Finset.range n).filter
    (fun q : ℕ × ℕ => isDiagonalEnds n q.1 q.2 ∧ p ∈ diagonalSegment n q.1 q.2)).card

/-- Interior intersection points, other than the center, at which exactly `m`
diagonals meet. -/
def meetingPoints (n m : ℕ) : Set ℂ :=
  {p | p ∈ gonInterior n ∧ p ≠ 0 ∧ numDiagonalsThrough n p = m}

/-- The 6- and 7-fold interior intersection conjecture for a regular `30k`-gon. -/
theorem main :
    ∀ k : ℕ, 0 < k →
      (∀ p : ℂ, p ∈ gonInterior (30 * k) → p ≠ 0 →
        numDiagonalsThrough (30 * k) p ≤ 7) ∧
      (Odd k →
        (meetingPoints (30 * k) 6).ncard = 4 * (30 * k) ∧
        (meetingPoints (30 * k) 7).ncard = 30 * k) ∧
      (Even k →
        (meetingPoints (30 * k) 6).ncard = 0 ∧
        (meetingPoints (30 * k) 7).ncard = 5 * (30 * k)) := by
  sorry

end OMA.S_oeis_a137939
