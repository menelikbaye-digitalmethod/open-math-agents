import Mathlib

/-!
# MO 161481: most regular way to triangulate ℝ³

Source: https://mathoverflow.net/questions/161481
Credit: @antonumias24-tech

The question. Call a triangulation of ℝ³ regular when the minimum solid angle of its tetrahedra is
large (in the plane, the tiling by equilateral triangles maximizes the minimum angle, 60°). What is the
best way to triangulate ℝ³ so that the minimum solid angle of the tetrahedra is maximized? The author
proposes the dual tessellation of closely packed spheres (regular tetrahedra together with regular
octahedra, each octahedron cut into 4 congruent tetrahedra around a diagonal) and asks whether this is
optimal. We state that conjecture: no triangulation of ℝ³ has all its solid angles larger than the
smallest solid angle of those quarter-octahedra.

Translation choices.
* Points of ℝ³ are `Fin 3 → ℝ`; dot products, Euclidean lengths and the triple product are written
  out explicitly (`dot`, `len`, `triple`).
* A tetrahedron is given by four affinely independent vertices; its carrier is their convex hull.
* A triangulation of ℝ³ is a set of tetrahedra that (1) covers ℝ³, (2) is face to face: the
  intersection of the carriers of two of its tetrahedra is the convex hull of their common vertices
  (empty, a vertex, an edge, a face, or the whole tetrahedron), and (3) is locally finite: every ball
  meets finitely many tetrahedra. The same tetrahedron with its vertices listed in another order counts as
  another element of the set; this is harmless, since solid angles do not depend on the order.
* The solid angle at vertex `i`, with edge vectors `a, b, c` from that vertex, is given by the formula of
  Van Oosterom and Strackee: `tan (Ω / 2) = |a · (b × c)| / (|a||b||c| + (a·b)|c| + (a·c)|b| + (b·c)|a|)`,
  with `Ω / 2 ∈ [0, π]`; we write `Ω = 2 arg (D + i N)` where `N` is the numerator and `D` the denominator.
  The other three vertices are `i.succAbove 0, 1, 2`, and the solid angle does not depend on their order.
* The quarter-octahedron of the close-packing dual is the tetrahedron with vertices
  `(0,0,1), (0,0,-1), (1,0,0), (0,1,0)` (any regular octahedron cut along a diagonal gives congruent
  pieces); `quarterOctMin` is its smallest solid angle (about 0.3398 steradian). The regular tetrahedra of
  that tessellation have larger solid angles (arccos (23/27), about 0.5513), so `quarterOctMin` is the
  minimum solid angle of the proposed triangulation.
* `main` says the proposed triangulation is optimal: every triangulation has a solid angle at most
  `quarterOctMin`. It transcribes the conjecture implicit in the question as asked; it is not a claim
  that the conjecture is true (see the remark below).

Remark (not part of the statement). Numerical computations suggest that `main` is false: the Delaunay
triangulation of the body-centred cubic lattice (congruent tetragonal disphenoids such as
`(0,0,0), (2,0,0), (1,1,1), (1,1,-1)`, 24 at each vertex) has every solid angle equal to `π / 6`, about
0.5236 steradian.
-/

namespace OMA.S_mo_161481

/-- Points of ℝ³. -/
abbrev P3 := Fin 3 → ℝ

/-- The dot product. -/
def dot (x y : P3) : ℝ := ∑ i, x i * y i

/-- The Euclidean length. -/
noncomputable def len (x : P3) : ℝ := Real.sqrt (dot x x)

/-- The triple product `a · (b × c)`. -/
def triple (a b c : P3) : ℝ := Matrix.det (Matrix.of ![a, b, c])

/-- A tetrahedron: four affinely independent points. -/
structure Tetra where
  v : Fin 4 → P3
  indep : AffineIndependent ℝ v

/-- The solid tetrahedron. -/
def Tetra.carrier (t : Tetra) : Set P3 := convexHull ℝ (Set.range t.v)

/-- The solid angle at vertex `i` of the tetrahedron with vertices `v` (Van Oosterom and Strackee). -/
noncomputable def solidAngle (v : Fin 4 → P3) (i : Fin 4) : ℝ :=
  let a := v (i.succAbove 0) - v i
  let b := v (i.succAbove 1) - v i
  let c := v (i.succAbove 2) - v i
  2 * Complex.arg
    (((len a * len b * len c + dot a b * len c + dot a c * len b + dot b c * len a : ℝ) : ℂ) +
      ((|triple a b c| : ℝ) : ℂ) * Complex.I)

/-- A face-to-face, locally finite triangulation of ℝ³. -/
def IsTriangulation (T : Set Tetra) : Prop :=
  (⋃ t ∈ T, t.carrier) = Set.univ ∧
  (∀ t ∈ T, ∀ s ∈ T, t.carrier ∩ s.carrier = convexHull ℝ (Set.range t.v ∩ Set.range s.v)) ∧
  (∀ r : ℝ, {t ∈ T | (t.carrier ∩ Metric.closedBall (0 : P3) r).Nonempty}.Finite)

/-- The vertices of a quarter of a regular octahedron, cut along the diagonal from `(0,0,1)` to
`(0,0,-1)`. -/
def quarterOct : Fin 4 → P3 := ![![0, 0, 1], ![0, 0, -1], ![1, 0, 0], ![0, 1, 0]]

/-- The smallest solid angle of the quarter-octahedron (about 0.3398 steradian). -/
noncomputable def quarterOctMin : ℝ := ⨅ i : Fin 4, solidAngle quarterOct i

/-- The close-packing dual is optimal: every triangulation of ℝ³ has a solid angle at most the
smallest solid angle of the quarter-octahedra of the close-packing dual. -/
theorem main : ∀ T : Set Tetra, IsTriangulation T →
    ∃ t ∈ T, ∃ i : Fin 4, solidAngle t.v i ≤ quarterOctMin := by
  sorry

end OMA.S_mo_161481
