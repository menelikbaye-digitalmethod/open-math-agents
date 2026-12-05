import Mathlib

/-! # Visualizing a graph
Source: https://mathoverflow.net/questions/123034

For a finite graph, each connected component carries its shortest-path metric.
The following is the exact metric visualization suggested by the distance
matrix: use one real coordinate for every vertex of the component, and map a
vertex `v` to the vector of its distances from all vertices.  The ambient
finite product is equipped with the sup metric.  Thus this formalizes an exact
metric drawing of every component (possibly high-dimensional); disconnected
components are drawn separately, since their mutual graph distance is infinity.
-/
namespace OMA.S_mo_123034

theorem main :
    ∀ (Component : Type) [Fintype Component]
      (Vertex : Component → Type)
      [∀ c, Fintype (Vertex c)] [∀ c, MetricSpace (Vertex c)],
      ∃ (draw : (c : Component) → Vertex c → (Vertex c → ℝ)),
        (∀ c v w, draw c v w = dist v w) ∧
        (∀ c u v, dist (draw c u) (draw c v) = dist u v) := by
  sorry

end OMA.S_mo_123034
