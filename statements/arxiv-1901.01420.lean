import Mathlib

/-!
# Metrizability of point-cosmic Baire groups

Taras Banakh and Olena Hryniv, *Some Baire category properties of topological
groups*, Theorem 1, equivalence of (1) and (2). https://arxiv.org/abs/1901.01420

A countable point-network at x is a sequence of sets such that, in each
neighborhood U of x, the union of its members contained in U is still a
neighborhood of x. A Hausdorff Baire topological group is metrizable exactly
when every point has such a network.
-/

namespace OMA.S_arxiv_1901_01420

open Set Filter Topology

def pointNetwork {G : Type} [TopologicalSpace G] (x : G) : Prop :=
  ∃ N : ℕ → Set G, ∀ U ∈ 𝓝 x, (⋃ i : ℕ, ⋃ _ : N i ⊆ U, N i) ∈ 𝓝 x

theorem main : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [BaireSpace G],
    TopologicalSpace.MetrizableSpace G ↔ ∀ x : G, pointNetwork x := by
  sorry

end OMA.S_arxiv_1901_01420
