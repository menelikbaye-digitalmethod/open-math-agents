import Mathlib

/-!
# Covering the sphere with an approximately planar grid

Source: https://mathoverflow.net/questions/391508 (Dmytro Taranovsky, 2021-04-29; CC BY-SA).
Credit: @Toolbloxindex

Equivalently, is it true that $∃ε>0 \, ∀n>20$ every triangulation of a sphere into $n$ triangles must have at least $ε\sqrt{n}$ edges longer than $(1+ε)s$ or shorter than $(1−ε)s$, where $s$ is the side-length of an equilateral triangle that covers $1/n$ of the area of the sphere?

Conventions: The sphere of positive real radius $R$ is centered at the origin of Mathlib's
Euclidean three-space. A spherical triangle has three linearly independent vertex vectors on
the sphere. Its closed region consists of the points on the sphere on positive rays through
the convex hull of those vertices. Its sides are the shorter great-circle arcs. A triangulation
is a finite set of such closed faces that cover the sphere and meet exactly in the spherical
face on their common vertices, including the empty face. The number of faces $n$ is a natural
number. Edge lengths are intrinsic arc lengths, computed as $R$ times the Mathlib angle between
the endpoint vectors. Edges are unordered two-element subsets of faces and are counted once.
For the reference equilateral spherical triangle, spherical excess gives the common angle
$A=(π+4π/n)/3$ and the spherical cosine rule gives the side length
$s=R\arccos(\cos A/(1-\cos A))$. The strict comparisons use real lengths and the edge count is
cast to the reals for comparison with $ε\sqrt n$.

Not stated here: The stronger bound depending on $ε$, the constructions and estimates for other
triangulations, and the discussion of coordinates, holonomy, and optimization problems.
-/

namespace OMA.S_mo_391508

/-- The ambient Euclidean space of the sphere. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- The part of the sphere lying on positive rays through the convex hull of the vertices. -/
def sphericalFace (R : ℝ) (vertices : Finset Point) : Set Point :=
  {x | x ∈ Metric.sphere (0 : Point) R ∧
    ∃ (t : ℝ), 0 < t ∧ ∃ y ∈ convexHull ℝ (vertices : Set Point), t • y = x}

/-- A face-to-face covering of the sphere by nondegenerate spherical triangles. -/
def IsSphericalTriangulation (R : ℝ) (faces : Finset (Finset Point)) : Prop :=
  (∀ f ∈ faces, f.card = 3 ∧ (↑f : Set Point) ⊆ Metric.sphere (0 : Point) R ∧
    LinearIndependent ℝ (fun v : (↑f : Set Point) => (v : Point))) ∧
  (⋃ f ∈ faces, sphericalFace R f) = Metric.sphere (0 : Point) R ∧
  ∀ f ∈ faces, ∀ g ∈ faces,
    sphericalFace R f ∩ sphericalFace R g = sphericalFace R (f ∩ g)

/-- The distinct unordered pairs of vertices appearing as sides of the faces. -/
def edges {Vertex : Type*} [DecidableEq Vertex]
    (faces : Finset (Finset Vertex)) : Finset (Finset Vertex) :=
  faces.biUnion (fun f => f.powersetCard 2)

/-- The length of the shorter great-circle arc between the endpoints on a sphere of radius R. -/
noncomputable def arcLength (R : ℝ) (x y : Point) : ℝ :=
  R * InnerProductGeometry.angle x y

/-- For n > 20, the side length of the equilateral spherical triangle of area 4πR²/n. -/
noncomputable def referenceLength (R : ℝ) (n : ℕ) (_hn : 20 < n) : ℝ :=
  let A := (Real.pi + 4 * Real.pi / (n : ℝ)) / 3
  R * Real.arccos (Real.cos A / (1 - Real.cos A))

/-- The distinct edges strictly outside the relative tolerance ε around the reference length s. -/
noncomputable def outlierEdges (R ε s : ℝ) (faces : Finset (Finset Point)) :
    Finset (Finset Point) := by
  classical
  exact (edges faces).filter (fun e =>
    ∃ x ∈ e, ∃ y ∈ e, x ≠ y ∧
      (arcLength R x y > (1 + ε) * s ∨ arcLength R x y < (1 - ε) * s))

theorem main :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (n : ℕ) (hn : 20 < n) (R : ℝ), (0 < R →
        ∀ faces : Finset (Finset Point),
          ((faces.card = n ∧ IsSphericalTriangulation R faces) →
            ε * Real.sqrt (n : ℝ) ≤
              ((outlierEdges R ε (referenceLength R n hn) faces).card : ℝ))) := by
  sorry

end OMA.S_mo_391508
