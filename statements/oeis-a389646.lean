import Mathlib

/-!
# A389646: edges to remove to make a triangle-free graph bipartite

Source: https://oeis.org/A389646
Credit: @jarrettbranch

A389646 is the maximum number of edges that need to be removed from a triangle-free graph on `n`
vertices to make it bipartite: `0, 0, 0, 0, 1, 1, 1, 2, 2, 4, ...`. The entry records:
*Erdős posed the problem of calculating this sequence and conjectured that n^2/25 edges would
always be sufficient. This would be sharp as the balanced blow-up of C_5 with class sizes n/5
needs at least n^2/25 edges removed to be made bipartite.*

Conventions:
* A graph on `n` vertices is a `SimpleGraph (Fin n)`. Triangle-free is `CliqueFree 3`, and
  bipartite is `Colorable 2`.
* "At most `n^2/25` edges" is `25 * |S| ≤ n^2` for the set `S` of removed edges, a subset of the
  edge set. `S` is finite since `Fin n` is.
-/

namespace OMA.S_oeis_a389646

/-- Erdős's conjecture (OEIS A389646): every triangle-free graph on `n` vertices can be made
bipartite by removing at most `n^2/25` edges. -/
theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 3 →
    ∃ S : Set (Sym2 (Fin n)), S ⊆ G.edgeSet ∧ 25 * S.ncard ≤ n ^ 2 ∧
      (G.deleteEdges S).Colorable 2 := by
  sorry

end OMA.S_oeis_a389646
