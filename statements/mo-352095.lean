import Mathlib

/-!
# Axis-parallel and slope-1 rectangles in an n-by-n grid of points

The question counts rectangles whose four vertices lie in an `n × n` square grid of points
(OEIS A085582). It states that the number of axis-parallel (slope 0) rectangles is
`C(n,2)^2` and that the number of rectangles of slope 1 (sides in the directions `(1,1)` and
`(1,-1)`) is `n (n-1)^2 (n-2) / 12`.

Formalization. The grid is `{0..n-1}²` (a point is a pair of naturals). A labelled rectangle is an
ordered cyclic labelling `(p, q, r, s)` of the four vertices of a (non-degenerate) rectangle:
`p + r = q + s` (the diagonals `pr` and `qs` bisect each other), the diagonals have equal length,
and the four points are pairwise distinct. Every rectangle has exactly `8` such labellings
(4 starting vertices and 2 orientations), so the number of rectangles is the number of labelled
rectangles divided by `8`. A labelled rectangle has slope 0 when the side `pq` is horizontal or
vertical, and slope 1 when the side `pq` has direction `(1,1)` or `(1,-1)`.
The theorem checks both counts for the grids `n = 2, 3, 4`:
`8 * C(n,2)^2` labelled axis-parallel rectangles and `8 * n (n-1)^2 (n-2) / 12`
labelled slope-1 rectangles (stated as `12 *` count `= 8 n (n-1)^2 (n-2)`).
The general formulas for all `n`, and the question's request for a formula for all slopes, are
not formalized.

Source: https://mathoverflow.net/questions/352095
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_352095

/-- `(p, q, r, s)` is a labelling of the vertices of a non-degenerate rectangle. -/
def isRect (p q r s : ℕ × ℕ) : Bool :=
  (p.1 + r.1 == q.1 + s.1) && (p.2 + r.2 == q.2 + s.2) &&
  (((p.1 : ℤ) - r.1) ^ 2 + ((p.2 : ℤ) - r.2) ^ 2 == ((q.1 : ℤ) - s.1) ^ 2 + ((q.2 : ℤ) - s.2) ^ 2) &&
  (p != q) && (q != r) && (r != s) && (s != p) && (p != r) && (q != s)

/-- The side `pq` is horizontal or vertical. -/
def axisSide (p q : ℕ × ℕ) : Bool := (p.1 == q.1) || (p.2 == q.2)

/-- The side `pq` has direction `(1,1)` or `(1,-1)`. -/
def diagSide (p q : ℕ × ℕ) : Bool :=
  ((p.1 : ℤ) - q.1 == (p.2 : ℤ) - q.2) || ((p.1 : ℤ) - q.1 == -((p.2 : ℤ) - q.2))

/-- Number of labelled rectangles in the `n × n` grid whose side `pq` satisfies `side`. -/
def labelled (n : ℕ) (side : ℕ × ℕ → ℕ × ℕ → Bool) : ℕ :=
  ((((Finset.range n ×ˢ Finset.range n) ×ˢ (Finset.range n ×ˢ Finset.range n)) ×ˢ
    ((Finset.range n ×ˢ Finset.range n) ×ˢ (Finset.range n ×ˢ Finset.range n))).filter
      fun t => isRect t.1.1 t.1.2 t.2.1 t.2.2 && side t.1.1 t.1.2).card

theorem main : ∀ n ∈ Finset.Icc 2 4,
    labelled n axisSide = 8 * (n.choose 2) ^ 2 ∧
    12 * labelled n diagSide = 8 * (n * (n - 1) ^ 2 * (n - 2)) := by
  sorry

end OMA.S_mo_352095
