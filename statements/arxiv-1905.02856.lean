import Mathlib

namespace OMA.S_arxiv_1905_02856

/-- The forbidden graph need only embed as a subgraph. Its nonedges
need not be preserved. -/
def ContainsSubgraph {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ f : W ↪ V, ∀ ⦃u v⦄, H.Adj u v → G.Adj (f u) (f v)

def IsDegenerate {V : Type} (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ S : Set V, S.Nonempty → ∃ v ∈ S, {u : V | u ∈ S ∧ G.Adj v u}.ncard ≤ d

/-- Every edge crossing the cut is counted in both orientations. -/
noncomputable def cutSize {V : Type} (G : SimpleGraph V) (side : V → Bool) : ℕ :=
  {e : V × V | G.Adj e.1 e.2 ∧ side e.1 ≠ side e.2}.ncard / 2

/-- Conjecture 1.2 of Li and Mani. For each forbidden graph, the constant
is uniform in the number of edges and the degeneracy bound.
Source: https://arxiv.org/abs/1905.02856 -/
theorem main :
    ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
      ∃ c : ℝ, 0 < c ∧
        ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (d : ℕ),
          1 ≤ d → 1 ≤ G.edgeSet.ncard → IsDegenerate G d → ¬ ContainsSubgraph G H →
          ∃ side : V → Bool,
            (1 / 2 + c / Real.sqrt (d : ℝ)) * (G.edgeSet.ncard : ℝ) ≤
              (cutSize G side : ℝ) := by
  sorry

end OMA.S_arxiv_1905_02856
