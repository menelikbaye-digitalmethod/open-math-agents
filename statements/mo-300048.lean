import Mathlib

/-! # Triangulations of convex surfaces
Source: https://mathoverflow.net/questions/300048

An extrinsic sufficient test on the vertex positions and triangle incidences. Straighten
each face to a Euclidean triangle, require its plane to be strictly supporting, and
require that the straight triangles project radially onto the whole sphere about some
interior point. The criterion does not need the metric of the curved triangles.
-/
namespace OMA.S_mo_300048
abbrev Space := EuclideanSpace ℝ (Fin 3)

def HullEdge {V : Type} (p : V → Space) (i j : V) : Prop :=
  i ≠ j ∧ ∃ (l : Space →ₗ[ℝ] ℝ) (b : ℝ), l ≠ 0 ∧
    l (p i) = b ∧ l (p j) = b ∧ ∀ k, k ≠ i → k ≠ j → l (p k) < b

/-- A sufficient extrinsic criterion for the edge graph of a geodesic triangulation
of a convex surface to agree with the convex-hull edge graph. -/
theorem main : ∀ {V : Type} [Fintype V] [DecidableEq V]
    (p : V → Space) (hp : Function.Injective p) (F : Finset (Finset V))
    (hvertices : ∀ i, ∃ s ∈ F, i ∈ s) (hF : ∀ s ∈ F, s.card = 3)
    (hsecond : ∀ s ∈ F, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∃ u ∈ F, s ∩ u = {i,j})
    (o : Space) (ho : o ∈ interior (convexHull ℝ (Set.range p)))
    (hplane : ∀ s ∈ F, ∃ (l : Space →ₗ[ℝ] ℝ) (b : ℝ), l o < b ∧
      (∀ i ∈ s, l (p i) = b) ∧ (∀ i ∉ s, l (p i) < b))
    (hcones : ∀ d : Space, d ≠ 0 → ∃ s ∈ F, ∃ t : ℝ, 0 < t ∧
      o + t • d ∈ convexHull ℝ (p '' (↑s : Set V))),
    ∀ i j, (i ≠ j ∧ ∃ s ∈ F, i ∈ s ∧ j ∈ s) ↔ HullEdge p i j := by
  sorry
end OMA.S_mo_300048
