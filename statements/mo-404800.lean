import Mathlib

/-!
# Sum of squared degrees in tripartite graph

Source: https://mathoverflow.net/questions/404800
Credit: @marcusbuffett

The asker asks whether the sum of squared degrees of a graph on n vertices is significantly less
than n^3 when the graph is tripartite and its edge set is a union of edge-disjoint triangles, and
in the reduced form: if the edge set of G is a union of triangles, no two sharing an edge, can the
number of cherries (ordered triples (u, v, w) with v adjacent to both u and w) be bounded by
O(n^2)? We state that no such bound holds, even for tripartite graphs. A cherry is counted with
u and w distinct, which only makes the count smaller.
-/

namespace OMA.S_mo_404800

/-- The edge set of `G` is the union of the triangles in `T`, no two of which share an edge. -/
def IsTriangleDecomposition {V : Type} (G : SimpleGraph V) (T : Set (Finset V)) : Prop :=
  (∀ t ∈ T, t.card = 3 ∧ ∀ x ∈ t, ∀ y ∈ t, x ≠ y → G.Adj x y) ∧
  (∀ u v, G.Adj u v → ∃ t ∈ T, u ∈ t ∧ v ∈ t) ∧
  (∀ t₁ ∈ T, ∀ t₂ ∈ T, ∀ u v, u ≠ v → u ∈ t₁ → v ∈ t₁ → u ∈ t₂ → v ∈ t₂ → t₁ = t₂)

/-- Ordered triples `(u, v, w)` with `u ≠ w` and `v` adjacent to both `u` and `w`. -/
def cherries {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ℕ :=
  (Finset.univ.filter fun p : V × V × V => G.Adj p.2.1 p.1 ∧ G.Adj p.2.1 p.2.2 ∧ p.1 ≠ p.2.2).card

theorem main :
    ¬ ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∃ c : V → Fin 3, ∀ u v, G.Adj u v → c u ≠ c v) →
      (∃ T : Set (Finset V), IsTriangleDecomposition G T) →
      cherries G ≤ C * Fintype.card V ^ 2 := by
  sorry

end OMA.S_mo_404800
