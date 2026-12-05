import Mathlib

namespace OMA.S_arxiv_1910_12109

/-- An induced diamond has an edge with two distinct, nonadjacent common neighbors. -/
def DiamondFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V, c ≠ d → G.Adj a b → G.Adj a c → G.Adj a d →
    G.Adj b c → G.Adj b d → ¬ G.Adj c d → False

/-- A co-diamond is an induced subgraph on four vertices with exactly one edge. -/
def CoDiamondFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V, c ≠ d → G.Adj a b → ¬ G.Adj a c → ¬ G.Adj a d →
    ¬ G.Adj b c → ¬ G.Adj b d → ¬ G.Adj c d → False

/-- Lemma 4 of Graph classes with linear Ramsey numbers (arXiv:1910.12109).
A diamond- and co-diamond-free graph with an independent set of size four is bipartite. -/
theorem main : ∀ {V : Type*} (G : SimpleGraph V), DiamondFree G → CoDiamondFree G →
    ∀ (f : Fin 4 ↪ V), (∀ i j, ¬ G.Adj (f i) (f j)) →
    G.IsBipartite := by
  sorry

end OMA.S_arxiv_1910_12109
