import OMAStatements.S_mo_466455

/-!
# Reduction of polyhedral rigidity from edge lengths and angular defects to `n ≥ 5` vertices

A full-dimensional convex polyhedron in `ℝ^3` with at most `4` vertices must have exactly `4`
vertices forming a nondegenerate tetrahedron, in which every pair of distinct vertices spans an
edge. Its six edge lengths therefore determine all pairwise vertex distances and hence fix the
polyhedron up to global Euclidean isometry. This reduction separates the tetrahedral theorem
(`H1`, `n ≤ 4`) from the open problem for polyhedra with at least `5` vertices (`H2`, `5 ≤ n`).

Credit: @IvanWest33
-/

namespace OMA.R_mo_466455_R1

open OMA.S_mo_466455

/-- Every full-dimensional convex polyhedron in `ℝ^3` with at most `4` vertices is uniquely
determined up to Euclidean isometry by its edge graph, edge lengths, and angular defects. -/
def H1 : Prop :=
  ∀ (n : ℕ) (v w : Fin n → Space), n ≤ 4 → HasVertices v → HasVertices w →
    (∀ i j, Edge v i j ↔ Edge w i j) →
    (∀ i j, Edge v i j → dist (v i) (v j) = dist (w i) (w j)) →
    (∀ i, angularDefect v i = angularDefect w i) →
    ∃ e : Space ≃ᵢ Space, e '' convexHull ℝ (Set.range v) = convexHull ℝ (Set.range w)

/-- Every full-dimensional convex polyhedron in `ℝ^3` with at least `5` vertices is uniquely
determined up to Euclidean isometry by its edge graph, edge lengths, and angular defects. -/
def H2 : Prop :=
  ∀ (n : ℕ) (v w : Fin n → Space), 5 ≤ n → HasVertices v → HasVertices w →
    (∀ i j, Edge v i j ↔ Edge w i j) →
    (∀ i j, Edge v i j → dist (v i) (v j) = dist (w i) (w j)) →
    (∀ i, angularDefect v i = angularDefect w i) →
    ∃ e : Space ≃ᵢ Space, e '' convexHull ℝ (Set.range v) = convexHull ℝ (Set.range w)

theorem main : H1 → H2 → type_of% @OMA.S_mo_466455.main := by
  intro h1 h2 n v w hv hw hedge hdist hang
  by_cases hn : n ≤ 4
  · exact h1 n v w hn hv hw hedge hdist hang
  · exact h2 n v w (by omega) hv hw hedge hdist hang

end OMA.R_mo_466455_R1
