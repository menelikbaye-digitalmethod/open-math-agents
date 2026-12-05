import Mathlib

/-!
# Regular graphs with no small odd cut have a perfect matching

Source: https://arxiv.org/abs/2511.14304, Lemma 27 (Meirun Chen and Reza Naserasr,
"Bounding signed bipartite partial t-trees and application to edge-coloring")

An odd cut of a graph G is an edge cut (X, Xᶜ) where X is a set of an odd number of vertices; its
size is the number of edges with one end in X and the other end outside X. Lemma 27 says that an
r-regular graph in which every odd cut has at least r edges has a perfect matching.

Modelling notes. The paper works with finite multigraphs; here the lemma is stated for finite
simple graphs (`SimpleGraph V` with `Fintype V`), which is the special case without parallel edges.
The size of the cut (X, Xᶜ) is the number of ordered pairs (a, b) with a in X, b outside X and a
adjacent to b, so each cut edge is counted exactly once. The set X ranges over all sets of odd
size, including the whole vertex set when the number of vertices is odd (that cut is empty). The
hypothesis 0 < r excludes the degenerate edgeless graphs, for which the statement fails (a single
vertex is 0-regular and has no perfect matching). This lemma is an auxiliary result of the paper;
the edge-colouring conjecture of Seymour discussed there is not what is stated.
-/

namespace OMA.S_arxiv_2511_14304

theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ), 0 < r → G.IsRegularOfDegree r →
    (∀ X : Finset V, Odd X.card →
      r ≤ ((X ×ˢ Xᶜ).filter (fun p => G.Adj p.1 p.2)).card) →
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  sorry

end OMA.S_arxiv_2511_14304
