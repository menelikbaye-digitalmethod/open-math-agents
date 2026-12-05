import FormalConjectures.Wikipedia.BergeFulkersonConjecture

-- Reduction BergeFulkersonConjecture.berge_fulkerson_conjecture.variants.fan_raspaud.R3 of The Fan–Raspaud conjecture (1994).
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R3

open SimpleGraph BergeFulkersonConjecture

-- A cubic graph is claw-free exactly when each vertex belongs to a triangle.
-- For this class see Zerafa, https://arxiv.org/abs/2609.28118.
def H1 : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
  IsCubic G → G.IsBridgeless →
  (∀ v : V, ∃ a b : V, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b) →
  ∃ M : Fin 3 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
    ∀ e, ¬ (e ∈ (M 0).edgeSet ∧ e ∈ (M 1).edgeSet ∧ e ∈ (M 2).edgeSet)

-- The remaining case has a vertex whose three neighbors form an independent set.
def H2 : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
  IsCubic G → G.IsBridgeless →
  (∃ v : V, ∀ a b : V, G.Adj v a → G.Adj v b → ¬ G.Adj a b) →
  ∃ M : Fin 3 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
    ∀ e, ¬ (e ∈ (M 0).edgeSet ∧ e ∈ (M 1).edgeSet ∧ e ∈ (M 2).edgeSet)

theorem main : H1 → H2 →
    type_of% @BergeFulkersonConjecture.berge_fulkerson_conjecture.variants.fan_raspaud := by
  intro hClawFree hOther V _ _ G _ hCubic hBridgeless
  by_cases hTri : ∀ v : V, ∃ a b : V, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b
  · exact hClawFree G hCubic hBridgeless hTri
  · push_neg at hTri
    exact hOther G hCubic hBridgeless hTri

end OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R3
