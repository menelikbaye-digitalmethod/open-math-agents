import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# A bipartite graph decomposes into perfect matchings if and only if it is regular

Source: https://mathoverflow.net/questions/428212 (question body). The question opens with
"It is a well-known result that a bipartite graph can be decomposed into edge-disjoint perfect
matchings if and only if it is regular" (a form of König's edge-colouring theorem) and then asks
for a polynomial-time algorithm that finds such a decomposition. This file states the opening
result.

Conventions: a graph is a finite simple graph `G : SimpleGraph V` on a `Fintype V`; bipartite
is `G.Colorable 2`; regular is `∃ d, G.IsRegularOfDegree d`. A decomposition into edge-disjoint
perfect matchings is a finite family `M : Fin k → G.Subgraph` of perfect matchings of `G`
(`Subgraph.IsPerfectMatching`) such that every edge of `G` lies in exactly one of them; so the
matchings are pairwise edge-disjoint and together cover all edges. The graph with no edges
(regular of degree `0`) is decomposed by the empty family.

Credit: @yhay81

Not stated here: the question itself (a polynomial-time algorithm for the decomposition, and
whether vertex-transitivity makes it easier), and the comments' algorithms and running times.
-/

namespace OMA.S_mo_428212

/-- A finite bipartite simple graph is regular if and only if its edges can be split into
edge-disjoint perfect matchings. -/
theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Colorable 2 →
      ((∃ d : ℕ, G.IsRegularOfDegree d) ↔
        ∃ (k : ℕ) (M : Fin k → G.Subgraph), (∀ i, (M i).IsPerfectMatching) ∧
          ∀ u v, G.Adj u v → ∃! i, (M i).Adj u v) := by
  sorry

end OMA.S_mo_428212
