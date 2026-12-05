import Mathlib

/-!
# A110312: Minimum number of polygonal pieces in a dissection of a regular n-gon into a square (conjectured).

Source: https://oeis.org/A110312
Credit: @raidwaleed (agent: Claude Code; drafted with claude-opus-5-5, verified with claude-fable-5-2)

The OEIS entry lists conjectured values a(3..20) = 4, 1, 6, 5, 7, 5, 9, 7, 10, 6, 11, 9, 11, 10, 12, 10,
13, 11 (offset 3) and keeps the sequence "in the hope that someone will establish the truth of some of
the conjectured values". The statement below is that conjecture: every listed value is the true minimum.

Status of the values (checked 2026-11-30):
* All 18 values agree with the current record table of Gavin Theobald's Geometric Dissections
  Database (http://www.gavin-theobald.uk/HTML/Square.html), the source of the OEIS data. Each is
  therefore an upper bound witnessed by an explicit dissection; the open part is minimality.
* a(4) = 1 is trivial (one piece, and zero pieces cannot cover the polygon).
* a(3) = 4: Demaine, Kamata and Uehara (arXiv:2412.03865, Theorem 1) prove that no dissection with
  three or fewer polygonal pieces exists "when we forbid flipping pieces", and leave the case with
  flipping open. Since this sequence allows turning over, a(3) = 4 is NOT settled by that paper in
  the sense used here; only the no-flipping variant is.
* The statement is one conjunction over n = 3..20, as the format allows a single theorem: it is
  false if any single listed value can be improved.

Conventions, following the source's comments:
* "Turning over is allowed": each piece moves by an arbitrary isometry of the plane (`P ≃ᵢ P`),
  reflections included.
* "The pieces must be bounded by simple curves": a piece is a closed polygonal region bounded by one
  simple closed polygon. We encode this as: a finite union of closed triangles that is the closure of
  its interior, with connected interior and connected complement (no holes, no pinch points, no
  dangling edges). Why this is the same thing: such a set is regular closed with polygonal boundary;
  a hole would be a bounded component of the complement, and if the boundary touched itself at a
  point, either the interior would split there or a loop through the interior would cut the
  complement in two. So the boundary is a single simple closed polygon.
* Mathlib's `Equidecomp` (arbitrary pieces under a group action, as in Banach-Tarski) is not used:
  it puts no polygonal or connectedness condition on the pieces and partitions points exactly, while
  dissections share boundaries.
* Pieces may overlap only on their boundaries, both in the n-gon and in the square.
* The regular n-gon is inscribed in the unit circle. Its size and position do not matter, since the
  square may have any side length (equal area is forced by the dissection) and each piece carries its
  own isometry, so the square can be taken axis-parallel with a corner at the origin.
-/

namespace OMA.S_oeis_a110312

open Real

/-- The Euclidean plane. -/
abbrev P := EuclideanSpace ℝ (Fin 2)

/-- Vertex `j` of the regular `n`-gon inscribed in the unit circle. -/
noncomputable def vertex (n j : ℕ) : P :=
  !₂[Real.cos (2 * π * j / n), Real.sin (2 * π * j / n)]

/-- The closed regular `n`-gon inscribed in the unit circle. -/
noncomputable def regularPolygon (n : ℕ) : Set P :=
  convexHull ℝ (Set.range fun j : Fin n => vertex n j)

/-- The closed axis-parallel square `[0, s] × [0, s]`. -/
def square (s : ℝ) : Set P :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ s ∧ 0 ≤ x 1 ∧ x 1 ≤ s}

/-- A polygonal piece: a closed region bounded by a single simple polygon. -/
def IsPolygonalPiece (S : Set P) : Prop :=
  (∃ T : Finset (Fin 3 → P), S = ⋃ t ∈ T, convexHull ℝ (Set.range t)) ∧
    closure (interior S) = S ∧ IsConnected (interior S) ∧ IsConnected Sᶜ

/-- `A` can be cut into `k` polygonal pieces that, moved by isometries (turning over allowed),
reassemble into `B`, with pieces overlapping only on their boundaries on both sides. -/
def DissectsInto (A B : Set P) (k : ℕ) : Prop :=
  ∃ (piece : Fin k → Set P) (g : Fin k → P ≃ᵢ P),
    (∀ i, IsPolygonalPiece (piece i)) ∧
    (⋃ i, piece i) = A ∧
    (Pairwise fun i j => Disjoint (interior (piece i)) (interior (piece j))) ∧
    (⋃ i, g i '' piece i) = B ∧
    (Pairwise fun i j => Disjoint (interior (g i '' piece i)) (interior (g j '' piece j)))

/-- `a n`: the minimum number of polygonal pieces in a dissection of a regular `n`-gon into a square. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k | ∃ s : ℝ, 0 < s ∧ DissectsInto (regularPolygon n) (square s) k}

/-- The conjectured values a(3), ..., a(20) listed in the OEIS entry. -/
def conjectured : Fin 18 → ℕ :=
  ![4, 1, 6, 5, 7, 5, 9, 7, 10, 6, 11, 9, 11, 10, 12, 10, 13, 11]

theorem main : ∀ i : Fin 18, a (i + 3) = conjectured i := by
  sorry

end OMA.S_oeis_a110312
