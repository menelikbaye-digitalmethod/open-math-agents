import Mathlib

/-!
Source: https://mathoverflow.net/questions/251600
Credit: @joaonevess

The question asks: If a topological set is triangulable, dose the triangulation
map gives it the (regular) CW complex structure?

The sole answer cites John M. Lee, Introduction to Topological Manifolds,
second edition, Proposition 5.33. As in that result, a triangulation is a
homeomorphism from the polyhedron of a locally finite Euclidean simplicial
complex, with the subspace topology. Mathlib's geometric simplicial complex
supplies the face and intersection axioms. Local finiteness is stated for
the closed simplices in the Euclidean ambient space, as in Lee's definition.

Faces of dimension n have n + 1 vertices. The CW complex lives on the whole
target space. Its open and closed cells are exactly the images, under the
specified triangulation map, of the relative interiors and closed convex
hulls of the corresponding simplices. Injectivity of each characteristic
map on its closed ball gives regularity. Mathlib uses the maximum norm on
the coordinate domain of a characteristic map, whose unit ball is a
topological ball of the required dimension.
-/

namespace OMA.S_mo_251600

open Set Metric Geometry Topology

universe u

abbrev Face {D : ℕ} (K : SimplicialComplex ℝ (Fin D → ℝ)) (n : ℕ) :=
  {s : Finset (Fin D → ℝ) // s ∈ K.faces ∧ s.card = n + 1}

theorem main : ∀ (D : ℕ) (K : SimplicialComplex ℝ (Fin D → ℝ)),
    LocallyFinite (fun s : K.faces => convexHull ℝ (s.1 : Set (Fin D → ℝ))) →
    ∀ (X : Type u) [TopologicalSpace X] (e : K.space ≃ₜ X),
      ∃ (C : CWComplex (Set.univ : Set X)) (face : ∀ n, C.cell n ≃ Face K n),
        ∀ n i, Set.InjOn (C.map n i) (closedBall 0 1) ∧
          (C.map n i '' closedBall 0 1) =
            e '' (Subtype.val ⁻¹' convexHull ℝ ((face n i).1 : Set (Fin D → ℝ))) ∧
          (C.map n i '' ball 0 1) =
            e '' (Subtype.val ⁻¹' intrinsicInterior ℝ
              (convexHull ℝ ((face n i).1 : Set (Fin D → ℝ)))) := by
  sorry

end OMA.S_mo_251600
