import OMAStatements.S_opg_odd_cycle_transversal_in_triangle_free_graphs

/-!
# Odd-cycle transversal: split off bipartite graphs

H1 is the case of a bipartite (`2`-colourable) graph `G`. A proper `2`-colouring alternates along
every walk, so every closed walk, in particular every cycle, has even length; the empty edge set
already works.
H2 is the remaining case: `G` is not `2`-colourable (it contains an odd cycle).
-/

-- Credit: @dogaozden

namespace OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R3

/-- Bipartite graphs. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 → G.Colorable 2 →
    ∃ S : Finset (Sym2 V), (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 ∧
      ∀ (v : V) (c : (G.deleteEdges (S : Set (Sym2 V))).Walk v v),
        c.IsCycle → Even c.length

/-- The remaining case: graphs that are not bipartite. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 → ¬ G.Colorable 2 →
    ∃ S : Finset (Sym2 V), (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 ∧
      ∀ (v : V) (c : (G.deleteEdges (S : Set (Sym2 V))).Walk v v),
        c.IsCycle → Even c.length

theorem main : H1 → H2 →
    type_of% @OMA.S_opg_odd_cycle_transversal_in_triangle_free_graphs.main := by
  intro h1 h2 V _ G hG
  by_cases h : G.Colorable 2
  · exact h1 V G hG h
  · exact h2 V G hG h

end OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R3
