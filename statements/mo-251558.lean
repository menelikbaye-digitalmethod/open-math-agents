import Mathlib

/-!
# A conjecture on longest paths in a bipartite+path graph

Source: https://mathoverflow.net/questions/251558
Credit: @JeremyDevs

Question (MathOverflow 251558, 2016). Conjecture: Let `G` be a connected simple graph with
minimum degree `3`. Suppose that for vertices `s` and `t` and a simple `(s,t)`-path `P`,
`G \ E(P)` is bipartite with stable classes of vertices `V(P)` and `V(G) - V(P)`. Then `P` is
not a longest simple `(s,t)`-path of `G`.

`main` states the conjecture.

Conventions:
* `G` is a finite simple graph on `V` with `G.minDegree = 3`; `P : G.Walk s t` with `P.IsPath`.
* The bipartiteness hypothesis says that every edge of `G` that is not an edge of `P` joins a
  vertex of `P` (`P.support`) to a vertex outside `P`.
* "Not a longest path" means there is a path from `s` to `t` with more edges.
-/

namespace OMA.S_mo_251558

/-- If every edge off the `(s,t)`-path `P` joins `V(P)` to its complement, in a connected graph
of minimum degree `3`, then `P` is not a longest `(s,t)`-path. -/
theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s t : V) (P : G.Walk s t),
    G.Connected → G.minDegree = 3 → P.IsPath →
    (∀ u v, G.Adj u v → s(u, v) ∉ P.edges → (u ∈ P.support ↔ v ∉ P.support)) →
    ∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length := by
  sorry

end OMA.S_mo_251558
