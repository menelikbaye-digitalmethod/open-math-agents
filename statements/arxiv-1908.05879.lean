import Mathlib

/-!
# Multiset Dimensions of Trees

Source: https://arxiv.org/abs/1908.05879
Credit: @faddat

Let `G` be a connected graph and `W` a set of vertices of `G`. The representation multiset of
a vertex `v` with respect to `W` is the multiset `r_m(v|W)` of the distances between `v` and
the vertices of `W`. If `r_m(u|W) ≠ r_m(v|W)` for every pair of distinct vertices `u, v`, then
`W` is an m-resolving set of `G`. If `G` has an m-resolving set, the cardinality of a smallest
one is the multiset dimension `md(G)`; otherwise `md(G) = ∞`.

Conjecture 2 of the paper: let `T` be a tree on `n` vertices. If `md(T) < ∞`, then
`md(T) ≤ n - diam(T) + 1`, and the bound is sharp.

Formalisation choices.

* Trees are `SimpleGraph`s on a finite vertex type satisfying `SimpleGraph.IsTree`; distances
  are `SimpleGraph.dist` and the diameter is `SimpleGraph.diam` (both are the usual finite
  quantities for a finite connected graph).
* `W` is a `Finset` of vertices and `r_m(v|W)` is the multiset obtained by mapping
  `w ↦ dist v w` over `W`.
* `md(T) < ∞` is: some m-resolving set exists. `md(T) ≤ n - diam(T) + 1` is: some m-resolving
  set `W` satisfies `|W| + diam(T) ≤ n + 1` (written additively to avoid natural subtraction;
  note `diam(T) ≤ n - 1`).
* The clause that the bound is sharp is read in its weakest form: there is a tree with finite
  multiset dimension for which equality holds, that is, every m-resolving set `W` satisfies
  `n + 1 ≤ |W| + diam(T)`. The paper gives the example of the star on 4 vertices with one edge
  subdivided `n - 4` times. This existence clause is the second conjunct.

Sanity check (done outside Lean): for all trees on at most 9 vertices with finite multiset
dimension the inequality holds, and equality occurs for trees on 5, 6, 7, 8 and 9 vertices.
-/

namespace OMA.S_arxiv_1908_05879

/-- `W` is an m-resolving set of `G`: distinct vertices have distinct multisets of distances
to the vertices of `W`. -/
def IsMResolving {V : Type} (G : SimpleGraph V) (W : Finset V) : Prop :=
  ∀ u v : V, u ≠ v → W.val.map (fun w => G.dist u w) ≠ W.val.map (fun w => G.dist v w)

/-- Conjecture 2: a tree with finite multiset dimension has `md(T) ≤ n - diam(T) + 1`, and
equality is attained by some tree. -/
theorem main :
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.IsTree →
      (∃ W : Finset V, IsMResolving G W) →
      ∃ W : Finset V, IsMResolving G W ∧ W.card + G.diam ≤ Fintype.card V + 1) ∧
    (∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsTree ∧
      (∃ W : Finset (Fin n), IsMResolving G W) ∧
      ∀ W : Finset (Fin n), IsMResolving G W → n + 1 ≤ W.card + G.diam) := by
  sorry

end OMA.S_arxiv_1908_05879
