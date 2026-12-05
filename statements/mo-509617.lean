import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Hull
import Mathlib.LinearAlgebra.AffineSpace.Independent

/-!
# Spacelike triangulations of convex polytopes

Source: https://mathoverflow.net/questions/509617
Question by Lukas Nullmeier; formalization by @momiji555.

`Space n` has dimension `n + 1`, covering every positive dimension.
The source's n-dimensional polytope is read as full-dimensional, as required
by its proposed triangulation into n-simplices and its outward facet normals.
The first coordinate is the distinguished time coordinate.

The slope condition is a uniform bound strictly below one on each face's
direction. Its homogeneous inequality avoids dividing by the spatial norm
of a vertical or zero vector. Supporting hyperplanes describe all proper
faces of a polytope; lower-dimensional and empty faces cause no extra condition.

A triangulation has finitely many full-dimensional simplices, covers the
polytope exactly, has disjoint interiors, and has common-face intersections.
Additional vertices are allowed: the source imposes no vertex restriction.
No proof of the existence of such a triangulation is claimed.
-/

namespace OMA.S_mo_509617

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

noncomputable def spatialNorm {n : ℕ} (v : Space n) : ℝ :=
  Real.sqrt (∑ i : Fin (n + 1), if i = 0 then 0 else (v i) ^ 2)

def SpacelikeDirection {n : ℕ} (W : Submodule ℝ (Space n)) : Prop :=
  ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ v ∈ W, |v 0| ≤ q * spatialNorm v

def SpacelikeFaces {n : ℕ} (P : Set (Space n)) : Prop :=
  ∀ u : Space n, u ≠ 0 → ∀ b : ℝ,
    (∀ x ∈ P, inner ℝ u x ≤ b) →
    SpacelikeDirection
      (affineSpan ℝ {x : Space n | x ∈ P ∧ inner ℝ u x = b}).direction

def IsFinitePolytope {n : ℕ} (P : Set (Space n)) : Prop :=
  ∃ S : Finset (Space n), P = convexHull ℝ (S : Set (Space n))

def simplexBody {n : ℕ} (v : Fin (n + 2) → Space n) : Set (Space n) :=
  convexHull ℝ (Set.range v)

theorem main :
    ∀ (n : ℕ) (P : Set (Space n)),
      IsFinitePolytope P → (interior P).Nonempty → SpacelikeFaces P →
      ∃ (m : ℕ) (v : Fin m → Fin (n + 2) → Space n),
        (∀ i, AffineIndependent ℝ (v i) ∧ SpacelikeFaces (simplexBody (v i))) ∧
        P = ⋃ i, simplexBody (v i) ∧
        (∀ i j, i ≠ j →
          Disjoint (interior (simplexBody (v i))) (interior (simplexBody (v j))) ∧
          simplexBody (v i) ∩ simplexBody (v j) =
            convexHull ℝ (Set.range (v i) ∩ Set.range (v j))) := by
  sorry

end OMA.S_mo_509617
