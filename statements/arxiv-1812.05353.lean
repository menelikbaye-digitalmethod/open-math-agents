import Mathlib

namespace OMA.S_arxiv_1812_05353

/-- The three orbits on ordered pairs are the diagonal, edges, and distinct nonedges. -/
def IsRankThree {V : Type} (G : SimpleGraph V) : Prop :=
  (∃ u v, G.Adj u v) ∧
  (∃ u v, u ≠ v ∧ ¬G.Adj u v) ∧
  ∀ a b c d, (a = b ↔ c = d) → (G.Adj a b ↔ G.Adj c d) →
    ∃ e : G ≃g G, e a = c ∧ e b = d

/-- Proposition 6.1 of Kristína Kováčiková, *Induced Subgraphs in Strongly Regular Graphs*,
arXiv:1812.05353 (2018). Every rank-three graph is strongly regular. -/
theorem main :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsRankThree G → ∃ k ℓ μ, G.IsSRGWith (Fintype.card V) k ℓ μ := by
  sorry

end OMA.S_arxiv_1812_05353
