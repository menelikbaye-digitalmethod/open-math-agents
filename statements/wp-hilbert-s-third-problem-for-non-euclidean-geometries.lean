import Mathlib

namespace OMA.S_wp_hilbert_s_third_problem_for_non_euclidean_geometries

open MeasureTheory
open scoped BigOperators

noncomputable section

inductive Geometry
  | spherical
  | hyperbolic

abbrev X3 := Fin 3 → ℝ
abbrev X4 := Fin 4 → ℝ

/-- The Euclidean or Lorentzian form in the ambient four-space. -/
def form (g : Geometry) (x y : X4) : ℝ :=
  (match g with
   | .spherical => x 0 * y 0
   | .hyperbolic => -(x 0 * y 0)) +
    ∑ j : Fin 3, x j.succ * y j.succ

def InModel (g : Geometry) (x : X4) : Prop :=
  match g with
  | .spherical => form g x x = 1
  | .hyperbolic => form g x x = -1 ∧ 0 < x 0

/-- The four vertex rays are independent. The outward normal to the
facet opposite vertex i pairs negatively with that vertex and vanishes on
the other three vertices. -/
structure Tetrahedron (g : Geometry) where
  vertex : Fin 4 → X4
  vertex_mem : ∀ i, InModel g (vertex i)
  independent : LinearIndependent ℝ vertex
  normal : Fin 4 → X4
  normal_pos : ∀ i, 0 < form g (normal i) (normal i)
  normal_pair : ∀ i j, form g (normal i) (vertex j) = if i = j then -1 else 0

def closedTetrahedron {g : Geometry} (T : Tetrahedron g) : Set X4 :=
  {x | InModel g x ∧ ∃ a : Fin 4 → ℝ, (∀ i, 0 ≤ a i) ∧ ∑ i, a i • T.vertex i = x}

def openTetrahedron {g : Geometry} (T : Tetrahedron g) : Set X4 :=
  {x | InModel g x ∧ ∃ a : Fin 4 → ℝ, (∀ i, 0 < a i) ∧ ∑ i, a i • T.vertex i = x}

structure Polyhedron (g : Geometry) where
  count : ℕ
  piece : Fin count → Tetrahedron g
  disjoint_interior : Pairwise (fun i j => Disjoint (openTetrahedron (piece i)) (openTetrahedron (piece j)))

def region {g : Geometry} (P : Polyhedron g) : Set X4 :=
  ⋃ i, closedTetrahedron (P.piece i)

def coordLift (t : ℝ) (u : X3) : X4 :=
  Fin.cons t u

def radiusSq (u : X3) : ℝ :=
  ∑ j, u j ^ 2

/-- The volume in curvature units plus or minus one. The equator has
zero spherical volume, so the two open hemisphere charts suffice. -/
def geometricVolume (g : Geometry) (S : Set X4) : ℝ :=
  match g with
  | .spherical =>
    (∫ u in {u | radiusSq u < 1 ∧ coordLift (Real.sqrt (1 - radiusSq u)) u ∈ S},
      (Real.sqrt (1 - radiusSq u))⁻¹) +
    (∫ u in {u | radiusSq u < 1 ∧ coordLift (-Real.sqrt (1 - radiusSq u)) u ∈ S},
      (Real.sqrt (1 - radiusSq u))⁻¹)
  | .hyperbolic =>
    ∫ u in {u | coordLift (Real.sqrt (1 + radiusSq u)) u ∈ S},
      (Real.sqrt (1 + radiusSq u))⁻¹

def edgeLength (g : Geometry) (x y : X4) : ℝ :=
  match g with
  | .spherical => Real.arccos (form g x y)
  | .hyperbolic => Real.arcosh (-form g x y)

def facetAngle {g : Geometry} (T : Tetrahedron g) (i j : Fin 4) : ℝ :=
  let x := T.normal i
  let y := T.normal j
  Real.arccos (-form g x y / (Real.sqrt (form g x x) * Real.sqrt (form g y y)))

abbrev AngleClass := ℝ ⧸ AddSubgroup.zmultiples Real.pi
abbrev DehnValue := TensorProduct ℤ ℝ AngleClass

def oppositeLength {g : Geometry} (T : Tetrahedron g) (i j : Fin 4) : ℝ :=
  ∑ p ∈ (Finset.univ : Finset (Fin 4 × Fin 4)).filter
      (fun p => p.1 < p.2 ∧ p.1 ≠ i ∧ p.1 ≠ j ∧ p.2 ≠ i ∧ p.2 ≠ j),
    edgeLength g (T.vertex p.1) (T.vertex p.2)

def tetrahedronDehn {g : Geometry} (T : Tetrahedron g) : DehnValue :=
  ∑ p ∈ (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 < p.2),
    TensorProduct.tmul ℤ (oppositeLength T p.1 p.2)
      (QuotientAddGroup.mk (facetAngle T p.1 p.2) : AngleClass)

def dehnInvariant {g : Geometry} (P : Polyhedron g) : DehnValue :=
  ∑ i, tetrahedronDehn (P.piece i)

def Congruent {g : Geometry} (A B : Tetrahedron g) : Prop :=
  ∃ L : X4 ≃ₗ[ℝ] X4,
    (∀ x y, form g (L x) (L y) = form g x y) ∧
    (∀ x, InModel g x ↔ InModel g (L x)) ∧
    L '' closedTetrahedron A = closedTetrahedron B

def ScissorsCongruent {g : Geometry} (P Q : Polyhedron g) : Prop :=
  ∃ A B : Polyhedron g, region A = region P ∧ region B = region Q ∧
    ∃ e : Fin A.count ≃ Fin B.count, ∀ i, Congruent (A.piece i) (B.piece (e i))

/-- The classical three-dimensional spherical and hyperbolic question for
geodesic polyhedra. Equal volume and Dehn invariant imply scissors congruence. -/
theorem main :
    ∀ (g : Geometry) (P Q : Polyhedron g),
      geometricVolume g (region P) = geometricVolume g (region Q) →
      dehnInvariant P = dehnInvariant Q →
      ScissorsCongruent P Q := by
  sorry

end

end OMA.S_wp_hilbert_s_third_problem_for_non_euclidean_geometries
