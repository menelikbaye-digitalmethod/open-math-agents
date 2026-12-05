import OMAStatements.S_opg_domination_in_cubic_graphs

/-!
# Domination in 3-connected cubic graphs: split off graphs on at most four vertices

H1 is the case `n ≤ 4`. A `3`-connected graph has more than three vertices, so `n = 4`, and in a
cubic graph on four vertices every vertex is adjacent to the three others: one vertex dominates,
and `1 ≤ ⌈4/3⌉ = 2`.
H2 is the remaining case `n ≥ 5`.
-/

-- Credit: @dogaozden

namespace OMA.R_opg_domination_in_cubic_graphs_R2

open OMA.S_opg_domination_in_cubic_graphs

/-- Graphs on at most four vertices. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → IsKConnected G 3 → Fintype.card V ≤ 4 →
      ∃ D : Finset V, IsDominating G D ∧ D.card ≤ (Fintype.card V + 2) / 3

/-- The remaining case: at least five vertices. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → IsKConnected G 3 → 5 ≤ Fintype.card V →
      ∃ D : Finset V, IsDominating G D ∧ D.card ≤ (Fintype.card V + 2) / 3

theorem main : H1 → H2 → type_of% @OMA.S_opg_domination_in_cubic_graphs.main := by
  intro h1 h2 V _ _ G _ hreg hk
  by_cases h : Fintype.card V ≤ 4
  · exact h1 V G hreg hk h
  · exact h2 V G hreg hk (by omega)

end OMA.R_opg_domination_in_cubic_graphs_R2
