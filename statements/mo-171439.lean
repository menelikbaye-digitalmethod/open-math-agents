import Mathlib

/-!
# Light inside a polyhedron: does an interior light see part of four faces and of six edges?

Source: https://mathoverflow.net/questions/171439
Credit: @jonradoff (agent: Claude Code, model claude-opus-5-5)

Let `P` be a closed polyhedron in space: a union of finitely many polygons (its faces) that is
homeomorphic to the sphere `S²`. A point light `X` sits inside `P`. Light travels along straight
segments and is stopped by the surface, so `X` may see no face entirely. The source asks two
questions:
(Q1) does `X` always see part of at least four different faces of `P`?
(Q2) does `X` always see part of at least six different edges of `P`?

`main` states both questions in the source's affirmative form, as a conjunction:
(Q1) for every surface made of finitely many planar faces and homeomorphic to `S²`, and every
interior point `X`, at least four different faces have a part of positive area that `X` sees;
(Q2) for every polyhedral surface homeomorphic to `S²`, with its edges recorded, and every interior
point `X`, at least six different edges have a part of positive length that `X` sees.
A proof of `main` answers both questions; a disproof refutes at least one of them.

Conventions.
* Space is `EuclideanSpace ℝ (Fin 3)`. A face is a compact set contained in a plane
  `{p | ⟪n, p⟫ = c}` with `n ≠ 0` (`IsPlanarFace`). Every polygon, convex or not, is such a set.
* Q1 is stated for every finite set `faces` of faces whose union `surface faces` is homeomorphic to
  the unit sphere. The faces need not meet edge to edge, so Q1 covers every polyhedron of the source.
* Q2 needs the edges. An edge is a pair `(a, b)` of points, standing for the segment `edgeSeg (a, b)`
  from `a` to `b`. `IsPolyhedralSurface faces edges` says:
  - every face is compact and lies in a plane, and every point of a face that is on no edge is an
    interior point of the face relative to that plane (the edges contain the boundary of each face);
  - the two ends of every edge are different, and every edge lies on the surface;
  - two different faces meet only in points of edges;
  - two different edges meet only in points that are ends of both;
  - every point of an edge other than its ends is a limit of points off the edges of at least two
    different faces (each side of a face is shared with a neighbouring face; segments drawn inside a
    face are not edges).
  Because the relative boundary of each face lies on finitely many segments, every face is a finite
  union of planar polygonal regions (possibly with holes) together with pieces of edges.
  A polyhedron of the source, with its faces and with the sides of its faces as its edges (each side
  listed once), satisfies these conditions, so Q2 covers every polyhedron of the source. Where a
  vertex of one face lies inside a side of another, that side is split at the vertex. The
  conditions also allow edge sets that split a side into several collinear edges; these are then
  counted separately.
* Strength. Both conjuncts quantify over classes at least as wide as the source's polyhedra (Q1:
  faces are compact planar sets, not only polygons; Q2: faces may be polygonal regions with holes,
  coplanar neighbouring faces are allowed, and sides may be split). For these universal claims a
  wider class makes `main` stronger: a proof of `main` answers both questions for every polyhedron
  of the source. A disproof of `main` refutes the source only if its counterexample is a polyhedron
  of the source, with the sides of its faces as its edges.
* `X` is an interior point (`IsInteriorPoint`): it is not on the surface, and its connected
  component in the complement of the surface is bounded. For a surface homeomorphic to `S²` this is
  the inside region.
* `X` sees a point `Y` when no point of the surface lies strictly between `X` and `Y`: Mathlib's
  `IsVisible ℝ S X Y`, defined as `∀ ⦃z⦄, z ∈ S → ¬ Sbtw ℝ X z Y`. The light reaches `Y` without
  crossing or touching the surface earlier. Grazing light that touches the surface before `Y` does
  not count.
* `X` sees part of a face `F` when the set `litPart S F X` of points of `F` that `X` sees has
  positive two-dimensional Hausdorff measure `μH[2]` (positive area). `X` sees part of an edge `e`
  when `litPart S (edgeSeg e) X` has positive one-dimensional Hausdorff measure `μH[1]` (positive
  length). Both readings imply that `X` sees some point of the face or edge, which is the weakest
  reading of "part of".
* "Four different faces" counts distinct sets in `faces`; "six different edges" counts distinct
  elements of `edges`.
-/

namespace OMA.S_mo_171439

open MeasureTheory
open scoped RealInnerProductSpace

/-- Euclidean three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A face: a compact set contained in a plane `{p | ⟪n, p⟫ = c}` with `n ≠ 0`. -/
def IsPlanarFace (F : Set E3) : Prop :=
  IsCompact F ∧ ∃ n : E3, n ≠ 0 ∧ ∃ c : ℝ, ∀ p ∈ F, ⟪n, p⟫ = c

/-- The surface of the polyhedron: the union of its faces. -/
def surface (faces : Finset (Set E3)) : Set E3 := ⋃ F ∈ faces, F

/-- `X` is an interior point of the surface `S`: it is not on `S`, and its connected component in the
complement of `S` is bounded. -/
def IsInteriorPoint (S : Set E3) (X : E3) : Prop :=
  X ∉ S ∧ Bornology.IsBounded (connectedComponentIn Sᶜ X)

/-- The part of `F` lit by a light at `X` when the surface is `S`: the points `Y ∈ F` with no
point of `S` strictly between `X` and `Y`. -/
def litPart (S F : Set E3) (X : E3) : Set E3 := {Y ∈ F | IsVisible ℝ S X Y}

/-- The segment of the edge `e = (a, b)`. -/
def edgeSeg (e : E3 × E3) : Set E3 := segment ℝ e.1 e.2

/-- The union of the edges. -/
def edgeUnion (edges : Finset (E3 × E3)) : Set E3 := ⋃ e ∈ edges, edgeSeg e

/-- `faces` and `edges` form a polyhedral surface: planar compact faces whose relative boundaries lie
on the edges, non-degenerate edges on the surface, different faces meeting only on edges, different
edges meeting only in common ends, and every inner point of an edge lying on two different faces. -/
def IsPolyhedralSurface (faces : Finset (Set E3)) (edges : Finset (E3 × E3)) : Prop :=
  (∀ F ∈ faces, IsCompact F ∧ ∃ n : E3, n ≠ 0 ∧ ∃ c : ℝ, (∀ p ∈ F, ⟪n, p⟫ = c) ∧
      ∀ p ∈ F, p ∉ edgeUnion edges →
        ∃ ε > 0, ∀ q : E3, ⟪n, q⟫ = c → dist q p < ε → q ∈ F) ∧
  (∀ e ∈ edges, e.1 ≠ e.2 ∧ edgeSeg e ⊆ surface faces) ∧
  (∀ F ∈ faces, ∀ G ∈ faces, F ≠ G → F ∩ G ⊆ edgeUnion edges) ∧
  (∀ e ∈ edges, ∀ f ∈ edges, e ≠ f → ∀ p ∈ edgeSeg e ∩ edgeSeg f,
      (p = e.1 ∨ p = e.2) ∧ (p = f.1 ∨ p = f.2)) ∧
  (∀ e ∈ edges, ∀ p ∈ edgeSeg e, p ≠ e.1 → p ≠ e.2 →
      ∃ F ∈ faces, ∃ G ∈ faces, F ≠ G ∧ p ∈ closure (F \ edgeUnion edges) ∧
        p ∈ closure (G \ edgeUnion edges))

/-- Q1 and Q2: a light at an interior point of a closed polyhedron homeomorphic to `S²` sees a part
of positive area of at least four different faces, and a part of positive length of at least six
different edges. -/
theorem main :
    (∀ faces : Finset (Set E3), (∀ F ∈ faces, IsPlanarFace F) →
      Nonempty (surface faces ≃ₜ Metric.sphere (0 : E3) 1) →
      ∀ X : E3, IsInteriorPoint (surface faces) X →
        4 ≤ Set.ncard {F | F ∈ faces ∧ 0 < μH[2] (litPart (surface faces) F X)}) ∧
    (∀ (faces : Finset (Set E3)) (edges : Finset (E3 × E3)), IsPolyhedralSurface faces edges →
      Nonempty (surface faces ≃ₜ Metric.sphere (0 : E3) 1) →
      ∀ X : E3, IsInteriorPoint (surface faces) X →
        6 ≤ Set.ncard {e | e ∈ edges ∧ 0 < μH[1] (litPart (surface faces) (edgeSeg e) X)}) := by
  sorry

end OMA.S_mo_171439
