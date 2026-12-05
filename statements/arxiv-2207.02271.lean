import Mathlib

/-!
# Maximum size of a triangle-free graph of maximum degree one

Milad Ahanjideh, Tınaz Ekim, and Mehmet Akif Yıldız, *Maximum size of a
triangle-free graph with bounded maximum degree and matching number*,
Theorem 4.1. https://arxiv.org/abs/2207.02271

Among finite triangle-free graphs of maximum degree at most one and matching
number at most `m`, the maximum number of edges is exactly `m`.
The degree condition is expressed as uniqueness of each vertex's neighbor.
-/

namespace OMA.S_arxiv_2207_02271

def admissible {V : Type} (G : SimpleGraph V) (m : ℕ) : Prop :=
  G.CliqueFree 3 ∧
  (∀ v a b, G.Adj v a → G.Adj v b → a = b) ∧
  ∀ M : G.Subgraph, M.IsMatching → M.edgeSet.ncard ≤ m

theorem main : ∀ m : ℕ,
    (∀ (V : Type) [Finite V] (G : SimpleGraph V),
      admissible G m → G.edgeSet.ncard ≤ m) ∧
    ∃ G : SimpleGraph (Fin m × Bool), admissible G m ∧ G.edgeSet.ncard = m := by
  sorry

end OMA.S_arxiv_2207_02271
