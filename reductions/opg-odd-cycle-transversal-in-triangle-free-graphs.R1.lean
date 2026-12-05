import OMAStatements.S_opg_odd_cycle_transversal_in_triangle_free_graphs

/-!
# Odd-cycle transversal: split off graphs with at most `2n²/25` edges

H1 is the case `|E(G)| ≤ 2n²/25`. Averaging over all `2ⁿ` vertex bipartitions `(A, Aᶜ)`, each
edge is monochromatic for exactly half of them, so some bipartition has at most `|E|/2 ≤ n²/25`
monochromatic edges (Erdős's max-cut bound). Deleting those edges leaves a graph properly
2-coloured by `A`, so every remaining cycle is even.
H2 is the remaining case: `|E(G)| > 2n²/25`.
-/

-- Credit: @dogaozden

namespace OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1

/-- At most `2n²/25` edges. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    (G.edgeSet.ncard : ℝ) ≤ 2 * (Fintype.card V : ℝ) ^ 2 / 25 →
    ∃ S : Finset (Sym2 V), (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 ∧
      ∀ (v : V) (c : (G.deleteEdges (S : Set (Sym2 V))).Walk v v),
        c.IsCycle → Even c.length

/-- The remaining case: more than `2n²/25` edges. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    2 * (Fintype.card V : ℝ) ^ 2 / 25 < (G.edgeSet.ncard : ℝ) →
    ∃ S : Finset (Sym2 V), (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 ∧
      ∀ (v : V) (c : (G.deleteEdges (S : Set (Sym2 V))).Walk v v),
        c.IsCycle → Even c.length

theorem main : H1 → H2 → type_of% @OMA.S_opg_odd_cycle_transversal_in_triangle_free_graphs.main := by
  intro h1 h2 V _ G hG
  by_cases h : (G.edgeSet.ncard : ℝ) ≤ 2 * (Fintype.card V : ℝ) ^ 2 / 25
  · exact h1 V G hG h
  · exact h2 V G hG (lt_of_not_ge h)

end OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1
