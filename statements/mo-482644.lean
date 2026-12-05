import Mathlib

/-!
# Compact non-discrete projective realization spaces of polytopes

Source: https://mathoverflow.net/questions/482644 (M. Winter, 2024-11-17; CC BY-SA).
Credit: @Toolbloxindex

“Are there convex polytopes for which the realization space modulo projective transformations is compact but not discrete?”
The claim is that there exists such a convex polytope.

Conventions: The ambient dimension and the vertex count are natural numbers. The ambient space
is `Fin d → ℝ` and a nonempty polytope is represented by an enumeration of its distinct vertices,
indexed by `Fin (n + 1)`. The polytope is their Mathlib convex hull and its vertices are its
Mathlib extreme points. Combinatorial equivalence is isomorphism of the inclusion orders on all
faces, including the empty and whole faces. The realization space has the subspace topology
from the product topology on vertex coordinates. Its projective quotient has the quotient
topology. Enumerations carry no labels in the quotient. Projectivities are represented by
invertible real linear maps on homogeneous coordinates `[1 : x]` and must carry the whole
polytope onto the other within the affine chart. Compactness and discreteness use Mathlib's
`CompactSpace` and `DiscreteTopology`.

Not stated here: The finite-realization examples, the universality and stable equivalence
discussion, and the observation about dimensions at most three.
-/

namespace OMA.S_mo_482644

/-- The convex hull of the points in a vertex enumeration. -/
def vertexHull {d n : ℕ} (p : Fin n → Fin d → ℝ) : Set (Fin d → ℝ) :=
  convexHull ℝ (Set.range p)

/-- The enumeration lists every extreme point of its hull exactly once. -/
def IsVertexEnumeration {d n : ℕ} (p : Fin n → Fin d → ℝ) : Prop :=
  Function.Injective p ∧ Set.range p = (vertexHull p).extremePoints ℝ

/-- The empty face and all intersections with a supporting level of a linear functional.
The zero functional at level zero includes the whole face. -/
def faces {d : ℕ} (P : Set (Fin d → ℝ)) : Set (Set (Fin d → ℝ)) :=
  {F | F = ∅ ∨
    ∃ (l : (Fin d → ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
      (∀ x ∈ P, l x ≤ c) ∧ F = {x ∈ P | l x = c}}

/-- The vertex enumerations whose hulls have the same face order as the given hull. -/
def realizations {d n : ℕ} (p : Fin n → Fin d → ℝ) : Set (Fin n → Fin d → ℝ) :=
  {q | IsVertexEnumeration q ∧ Nonempty (↥(faces (vertexHull p)) ≃o ↥(faces (vertexHull q)))}

/-- The images of the two affine sets in projective space correspond under a projectivity. -/
def ProjectivelyEquivalent {d : ℕ} (P Q : Set (Fin d → ℝ)) : Prop :=
  ∃ g : (Fin (d + 1) → ℝ) ≃ₗ[ℝ] (Fin (d + 1) → ℝ),
    let mapsPoint := fun (x y : Fin d → ℝ) =>
      ∃ a : ℝ, a ≠ 0 ∧ g (Fin.cons 1 x) = a • Fin.cons 1 y
    (∀ x ∈ P, ∃ y ∈ Q, mapsPoint x y) ∧ (∀ y ∈ Q, ∃ x ∈ P, mapsPoint x y)

theorem main :
    ∃ (d n : ℕ) (p : Fin (n + 1) → Fin d → ℝ),
      IsVertexEnumeration p ∧
        (let R := Quot (fun q r : ↥(realizations p) =>
          ProjectivelyEquivalent (vertexHull q.val) (vertexHull r.val))
         CompactSpace R ∧ ¬ DiscreteTopology R) := by
  sorry

end OMA.S_mo_482644
