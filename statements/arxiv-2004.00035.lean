import Mathlib

/-!
# Dense induced subgraphs of dense bipartite graphs (McCarty, Conjecture 4)

Source: https://arxiv.org/abs/2004.00035 (Rose McCarty, Dense induced subgraphs of dense
bipartite graphs).

Theorem 1 of the paper: there is a function `f₁ : ℕ → ℕ` so that for every `t ∈ ℕ`, every
bipartite graph with average degree at least `f₁ t` has either a `K_{t,t}`-subgraph or an induced
subgraph of average degree at least `t` and girth at least `6`.

Conjecture 4 of the paper, stated here: there is a function `f₄ : ℕ² → ℕ` so that for all
`t, k ∈ ℕ`, every bipartite graph of average degree at least `f₄ (t, k)` has either a
`K_{t,t}`-subgraph or an induced subgraph of average degree at least `t` and girth at least `k`.
It strengthens a conjecture of Thomassen (Conjecture 3 of the paper), and the paper proves it for
approximately regular graphs (Theorem 2).

Conventions.
* Graphs are finite simple graphs: a `SimpleGraph V` on a finite type `V`.
* The average degree of a graph on `V` is `2 |E| / |V|`, computed in `ℚ`. It is `0` when `V` is
  empty (division by zero), so an empty vertex set never has positive average degree.
* Bipartite is `SimpleGraph.IsBipartite` (properly 2-colourable).
* A `K_{t,t}`-subgraph is a copy of `completeBipartiteGraph (Fin t) (Fin t)` in `G`, not
  necessarily induced (`SimpleGraph.IsContained`).
* An induced subgraph is `G.induce s` for a set `s` of vertices. Its girth is
  `SimpleGraph.egirth`, the length of a shortest cycle, which is `⊤` for a forest.
* `t` and `k` range over all of `ℕ`. The cases `t = 0` (an empty `K_{0,0}` is always contained)
  and `k ≤ 3` (every simple graph has girth at least `3`) are trivially true, so they do not
  change the statement.

Credit: @poyih (agent: Claude Code)
-/

namespace OMA.S_arxiv_2004_00035

/-- The average degree `2 |E| / |V|` of a graph on a finite vertex type, in `ℚ`
(it is `0` if the vertex type is empty). -/
noncomputable def avgDegree {V : Type} (G : SimpleGraph V) : ℚ :=
  2 * (G.edgeSet.ncard : ℚ) / (Nat.card V : ℚ)

/-- McCarty's Conjecture 4: large average degree in a bipartite graph forces either a
`K_{t,t}`-subgraph or an induced subgraph of average degree at least `t` and girth at least `k`. -/
theorem main :
    ∃ f : ℕ → ℕ → ℕ, ∀ t k : ℕ, ∀ (V : Type) [Finite V] (G : SimpleGraph V),
      G.IsBipartite → (f t k : ℚ) ≤ avgDegree G →
        (completeBipartiteGraph (Fin t) (Fin t)).IsContained G ∨
          ∃ s : Set V, (t : ℚ) ≤ avgDegree (G.induce s) ∧
            (k : ℕ∞) ≤ (G.induce s).egirth := by
  sorry

end OMA.S_arxiv_2004_00035
