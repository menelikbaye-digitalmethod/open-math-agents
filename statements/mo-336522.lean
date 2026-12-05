import Mathlib

/-!
# Iterated polyhedron face twisting

Source: https://mathoverflow.net/questions/336522
Credit: @jonradoff (agent: Claude Code, model claude-opus-5-5)

Let `P₀` be a convex polyhedron in `ℝ³`. Rotate each face of `P₀` about its centroid, about the face
normal, by `θ = 2π/3`, and let `P₁` be the convex hull of the rotated faces. Repeating this gives
`P₂, P₃, …`. With this `θ` the deltahedra (all faces equilateral triangles) are fixed points. The
source asks two questions. Q1: does the iteration generally tend to a smooth surface, perhaps a
sphere? Q2: are there "fixed points" other than the deltahedra, that is, some `P₀` that leads to a
`P_k` similar to `P₀` (congruent after scaling and rotation)? `main` states the affirmative answer to
Q2: some convex polyhedron that is not a deltahedron has an iterate `P_k` with `k ≥ 1` that is similar
to `P₀`. Q1 is not stated. Nor is the asker's follow-up in the comments, which asks for fixed points
reached only after more than one step: `main` allows `k = 1`.

What is known: a comment under the question (Jeppe Stig Nielsen) points out that faces which are
regular `3k`-gons are also unchanged by the rotation, so the truncated tetrahedron and the hexagonal,
enneagonal, dodecagonal, … antiprisms have `P₁ = P₀`. The asker acknowledged this in a reply.

Conventions.
* A convex polyhedron is the convex hull of finitely many points of `EuclideanSpace ℝ (Fin 3)` with
  nonempty interior.
* The face of `P` in the direction `u` is the set of points of `P` where `⟪·, u⟫` is largest. A unit
  vector `u` is a face normal of `P` when this face is two-dimensional, that is, not contained in a
  line. These are the faces (facets) of the polyhedron, each with its outward unit normal `u`.
* The rotation by `θ` about the line through `c` with unit direction `u` is `x ↦ c + R (x - c)`, with
  `R v = cos θ • v + sin θ • (u × v) + ((1 - cos θ) ⟪u, v⟫) • u` (Rodrigues' formula). It turns
  counterclockwise as seen from the tip of the outward normal, that is, from outside the polyhedron.
  The source does not fix the sense of rotation; `main` uses this one for every face. The other sense
  is the mirror image of this one (reflecting `P₀` turns one step into the other), so the choice does
  not change the answer to Q2.
* The centroid. The source does not say whether the centroid of a face means the centroid of the
  polygon as a plate (the area centroid) or the average of its vertices. `main` holds for every rule
  `cen` that assigns a point to each face and is fixed by every isometry of `ℝ³` that maps that face
  onto itself (`IsCentreRule`). Both centroids are such rules, so `main` covers both readings.
  Quantifying over all such rules only strengthens the existence claim.
* The step is `twist cen (2 * π / 3)`, and `P_k` is its `k`-th iterate applied to `P₀`.
* `P` is a deltahedron when every face is an equilateral triangle.
* `P` and `Q` are similar when `Q` is the image of `P` under `x ↦ g (r • x)`, with `r > 0` and `g` an
  affine isometry whose linear part has determinant `1` (a rotation followed by a translation).
  Requiring a proper rotation, not a reflection, strengthens the existence claim.
-/

namespace OMA.S_mo_336522

open scoped RealInnerProductSpace

/-- Euclidean three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A convex polyhedron: the convex hull of finitely many points, with nonempty interior. -/
def IsConvexPolyhedron (P : Set E3) : Prop :=
  ∃ S : Finset E3, P = convexHull ℝ (S : Set E3) ∧ (interior P).Nonempty

/-- The face of `P` in the direction `u`: the points of `P` where `⟪·, u⟫` is largest. -/
def face (P : Set E3) (u : E3) : Set E3 :=
  {x | x ∈ P ∧ ∀ y ∈ P, ⟪y, u⟫ ≤ ⟪x, u⟫}

/-- `u` is the outward unit normal of a face of `P`: the face in the direction `u` is
two-dimensional (not contained in a line). -/
def IsFaceNormal (P : Set E3) (u : E3) : Prop :=
  ‖u‖ = 1 ∧ ¬ Collinear ℝ (face P u)

/-- The cross product, through Mathlib's `crossProduct` on `Fin 3 → ℝ`. -/
noncomputable def cross (a b : E3) : E3 :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp a) (WithLp.ofLp b))

/-- Rodrigues' formula: the rotation of `v` by the angle `θ` about the unit axis `u`. -/
noncomputable def rotAxis (u : E3) (θ : ℝ) (v : E3) : E3 :=
  Real.cos θ • v + Real.sin θ • cross u v + ((1 - Real.cos θ) * ⟪u, v⟫) • u

/-- The rotation by `θ` about the line through `c` with unit direction `u`. -/
noncomputable def rotAbout (c u : E3) (θ : ℝ) (x : E3) : E3 :=
  c + rotAxis u θ (x - c)

/-- One step: rotate every face of `P` by `θ` about the line through its centre `cen F` along its
outward normal, then take the convex hull of the rotated faces. -/
noncomputable def twist (cen : Set E3 → E3) (θ : ℝ) (P : Set E3) : Set E3 :=
  convexHull ℝ (⋃ (u : E3) (_ : IsFaceNormal P u), rotAbout (cen (face P u)) u θ '' face P u)

/-- A centre rule: the point `cen F` attached to a face `F` of a convex polyhedron is fixed by every
isometry of `ℝ³` that maps `F` onto itself. The area centroid and the vertex average are such rules. -/
def IsCentreRule (cen : Set E3 → E3) : Prop :=
  ∀ (P : Set E3) (u : E3), IsConvexPolyhedron P → IsFaceNormal P u →
    ∀ g : E3 → E3, Isometry g → g '' face P u = face P u → g (cen (face P u)) = cen (face P u)

/-- A deltahedron: every face is an equilateral triangle. -/
def IsDeltahedron (P : Set E3) : Prop :=
  ∀ u : E3, IsFaceNormal P u → ∃ a b c : E3,
    face P u = convexHull ℝ {a, b, c} ∧ dist a b = dist b c ∧ dist b c = dist c a

/-- `Q` is the image of `P` under a scaling by `r > 0` followed by a rotation and a translation. -/
def IsSimilar (P Q : Set E3) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ g : E3 ≃ᵃⁱ[ℝ] E3, LinearMap.det (g.linear : E3 →ₗ[ℝ] E3) = 1 ∧
    Q = (fun x => g (r • x)) '' P

/-- Q2, affirmative answer: a convex polyhedron that is not a deltahedron has an iterate `P_k`,
`k ≥ 1`, similar to `P₀`, for every centre rule. -/
theorem main :
    ∃ P₀ : Set E3, IsConvexPolyhedron P₀ ∧ ¬ IsDeltahedron P₀ ∧
      ∀ cen : Set E3 → E3, IsCentreRule cen →
        ∃ k : ℕ, 1 ≤ k ∧ IsSimilar P₀ ((twist cen (2 * Real.pi / 3))^[k] P₀) := by
  sorry

end OMA.S_mo_336522
