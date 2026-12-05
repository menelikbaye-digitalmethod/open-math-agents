import Mathlib

/-!
# A320422: tiles in a regular n-gon cut by vertex-to-edge-midpoint diagonals

Source: https://oeis.org/A320422
Credit: @prbuckley

Draw a regular n-gon and, from each of its n vertices, the n-2 segments to the
midpoints of the edges not incident to that vertex. The sequence counts the
non-overlapping polygonal tiles inside the n-gon bounded by these segments and
the sides of the n-gon.

A comment of Thomas Young (5 Jan 2019) conjectures a closed form for odd
n = 2k+1: a(2k+1) = k(2k+1)(4k²-3k+5)/3. The listed data begin at n = 3
(a(3) = 6, a(5) = 50, a(7) = 224, …), matching this formula for k ≥ 1.
-/

namespace OMA.S_oeis_a320422

open scoped ComplexConjugate

/-- Vertices of the regular `n`-gon inscribed in the unit circle. -/
noncomputable def vertex (n k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * k / n)

/-- Midpoint of the edge joining vertices `k` and `k+1` (indices modulo `n`). -/
noncomputable def edgeMidpoint (n k : ℕ) : ℂ :=
  (vertex n k + vertex n ((k + 1) % n)) / 2

/-- The closed segments from each vertex to the midpoints of the non-incident edges. -/
def diagonalSet (n : ℕ) : Set ℂ :=
  ⋃ i ∈ Finset.range n, ⋃ k ∈ Finset.range n,
    ⋃ (_ : i ≠ k ∧ i ≠ (k + 1) % n),
      segment ℝ (vertex n i) (edgeMidpoint n k)

/-- Interior of the convex regular `n`-gon. -/
def gonInterior (n : ℕ) : Set ℂ :=
  interior (convexHull ℝ (Set.range fun k : Fin n => vertex n k.val))

/-- The open tiles: connected components of the gon interior minus the diagonals. -/
def tiles (n : ℕ) : Set (Set ℂ) :=
  connectedComponentIn (gonInterior n \ diagonalSet n) '' (gonInterior n \ diagonalSet n)

/-- The number of such tiles, `a(n)`. -/
noncomputable def a (n : ℕ) : ℕ := (tiles n).ncard

/-- Closed form for odd `n = 2k+1`. -/
theorem main :
    ∀ k : ℕ, 0 < k →
      a (2 * k + 1) = k * (2 * k + 1) * (4 * k ^ 2 - 3 * k + 5) / 3 := by
  sorry

end OMA.S_oeis_a320422
