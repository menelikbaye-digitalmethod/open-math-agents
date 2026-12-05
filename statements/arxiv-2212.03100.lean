import Mathlib

/-!
# Splitting a 1-factorization: Conjecture 1.3 of Anastos, Fabian, Müyesser, Szabó

Source: https://arxiv.org/abs/2212.03100 (v2), Michael Anastos, David Fabian, Alp Müyesser,
Tibor Szabó, *Splitting matchings and the Ryser-Brualdi-Stein conjecture for multisets*.

Conjecture 1.3 (quoted): Let G be a graph on 2n vertices whose edge set is decomposed into
perfect matchings M1, M2 and M3 and let a1, a2, a3 be non-negative integers such that
a1 + a2 + a3 = n - 1. If G has a component that is not isomorphic to a K4, then there exists a
matching M in G such that |M ∩ Mi| = ai for each i ∈ {1, 2, 3}.

Formalization notes.
* The vertex type `V` is an arbitrary finite type with `2 * n` elements; `G` is a simple graph
  on it (the paper says graph, and the matchings are edge-disjoint, so there are no parallel
  edges).
* The perfect matchings `M₁ M₂ M₃` are subgraphs of `G` (`Subgraph.IsPerfectMatching`).
  Decomposed means: their edge sets are pairwise disjoint and their union is `E(G)`.
* A matching `M` in `G` is a subgraph of `G` with `Subgraph.IsMatching`; `|M ∩ Mi|` is the number
  of common edges, `(M.edgeSet ∩ Mᵢ.edgeSet).ncard` (all these sets are finite).
* A component of `G` is the subgraph induced on the support of a connected component;
  not isomorphic to a K4 means there is no graph isomorphism onto the complete graph on `Fin 4`.
* `a₁ + a₂ + a₃ = n - 1` uses natural subtraction; for `n = 0` there are no components, so the
  hypothesis on components already fails.
-/

namespace OMA.S_arxiv_2212_03100

theorem main :
    ∀ (V : Type) [Fintype V] (n : ℕ) (G : SimpleGraph V) (M₁ M₂ M₃ : G.Subgraph)
      (a₁ a₂ a₃ : ℕ),
      Fintype.card V = 2 * n →
      M₁.IsPerfectMatching → M₂.IsPerfectMatching → M₃.IsPerfectMatching →
      Disjoint M₁.edgeSet M₂.edgeSet → Disjoint M₁.edgeSet M₃.edgeSet →
      Disjoint M₂.edgeSet M₃.edgeSet →
      G.edgeSet = M₁.edgeSet ∪ M₂.edgeSet ∪ M₃.edgeSet →
      a₁ + a₂ + a₃ = n - 1 →
      (∃ c : G.ConnectedComponent,
        ¬ Nonempty (G.induce c.supp ≃g (⊤ : SimpleGraph (Fin 4)))) →
      ∃ M : G.Subgraph, M.IsMatching ∧
        (M.edgeSet ∩ M₁.edgeSet).ncard = a₁ ∧
        (M.edgeSet ∩ M₂.edgeSet).ncard = a₂ ∧
        (M.edgeSet ∩ M₃.edgeSet).ncard = a₃ := by
  sorry

end OMA.S_arxiv_2212_03100
