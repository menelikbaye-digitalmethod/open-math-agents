import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.Topology

/-!
# Regular triangulations of star-convex polyhedra with given boundary

Source: https://mathoverflow.net/questions/336499

The input is a finite polyhedron in real (n)-space and its geometric simplicial boundary.
Strict star-convexity is expressed by an interior point whose open segments to the entire
polyhedron remain in the interior. The output is a finite geometric triangulation of the
whole polyhedron with exactly the given boundary complex. Every maximal simplex is
full-dimensional, as expressed by nonempty ambient interior. Interior vertices are arbitrary.

Regularity uses the visible supporting-affine-function criterion for convex bending across
interior codimension-one faces. The affine piece on a maximal simplex is strictly below the
height at each point outside that simplex joined to its interior through the interior of the
polyhedron. Convex bending gives convexity along interior segments by perturbing them
to cross facets transversely and passing to the limit. If a visible point outside a simplex
attained equality with its affine piece, the region of equality would contain the convex
hull of an interior point beyond the simplex and a small ball inside the simplex.
A segment in this region crossing the simplex's boundary transversely would contradict
strict bending. Conversely, applying the criterion near the relative interior of a shared
facet gives the positive bend across that facet.
-/

namespace OMA.S_mo_336499

open Set Geometry

abbrev Space (n : ℕ) := Fin n → ℝ

def FinitePolyhedron {n : ℕ} (P : Set (Space n)) : Prop :=
  ∃ C : Set (Finset (Space n)), C.Finite ∧ P = ⋃ s ∈ C, convexHull ℝ (s : Set (Space n))

def IsStrictlyStarConvex {n : ℕ} (P : Set (Space n)) : Prop :=
  ∃ x ∈ interior P, ∀ y ∈ P, openSegment ℝ x y ⊆ interior P

def Boundary {n : ℕ} (K : SimplicialComplex ℝ (Space n)) (P : Set (Space n)) :
    Set (Finset (Space n)) :=
  {s ∈ K.faces | convexHull ℝ (s : Set (Space n)) ⊆ frontier P}

def IsSimplicialBoundary {n : ℕ} (P : Set (Space n))
    (B : SimplicialComplex ℝ (Space n)) : Prop :=
  B.faces.Finite ∧ B.space = frontier P ∧ ∀ s ∈ B.facets, s.card = n

def IsRegular {n : ℕ} (K : SimplicialComplex ℝ (Space n)) : Prop :=
  ∃ h : Space n → ℝ, ∀ s ∈ K.facets,
    ∃ a : Space n →ᵃ[ℝ] ℝ, EqOn a h (convexHull ℝ (s : Set (Space n))) ∧
      ∀ x ∈ interior (convexHull ℝ (s : Set (Space n))), ∀ y ∈ K.space,
        openSegment ℝ x y ⊆ interior K.space →
        y ∉ convexHull ℝ (s : Set (Space n)) → a y < h y

theorem main : ∀ (n : ℕ) (P : Set (Space n)) (B : SimplicialComplex ℝ (Space n)),
    FinitePolyhedron P → IsStrictlyStarConvex P → IsSimplicialBoundary P B →
      ∃ K : SimplicialComplex ℝ (Space n),
        K.faces.Finite ∧ K.space = P ∧
          (∀ s ∈ K.facets, (interior (convexHull ℝ (s : Set (Space n)))).Nonempty) ∧
          Boundary K P = B.faces ∧ IsRegular K := by sorry

end OMA.S_mo_336499
