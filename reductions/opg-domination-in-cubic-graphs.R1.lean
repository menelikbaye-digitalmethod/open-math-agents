import OMAStatements.S_opg_domination_in_cubic_graphs

/-!
# Domination in 3-connected cubic graphs: split off Hamiltonian graphs

H1 is the case of graphs with a Hamiltonian cycle `c 0, c 1, …, c m, c 0`. Every third vertex
`c 0, c 3, c 6, …` of the cycle dominates it: `c i` with `i ≡ 1 (mod 3)` follows a chosen vertex,
`c i` with `i ≡ 2 (mod 3)` precedes one (the last vertex wraps round to `c 0`). This uses
`⌈n/3⌉` vertices.
H2 is the remaining case: non-Hamiltonian 3-connected cubic graphs.
-/

-- Credit: @dogaozden

namespace OMA.R_opg_domination_in_cubic_graphs_R1

open OMA.S_opg_domination_in_cubic_graphs

/-- Hamiltonian 3-connected cubic graphs. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → IsKConnected G 3 →
    (∃ (m : ℕ) (c : Fin (m + 1) → V), Function.Bijective c ∧ ∀ i, G.Adj (c i) (c (i + 1))) →
      ∃ D : Finset V, IsDominating G D ∧ D.card ≤ (Fintype.card V + 2) / 3

/-- Non-Hamiltonian 3-connected cubic graphs. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → IsKConnected G 3 →
    (¬ ∃ (m : ℕ) (c : Fin (m + 1) → V), Function.Bijective c ∧ ∀ i, G.Adj (c i) (c (i + 1))) →
      ∃ D : Finset V, IsDominating G D ∧ D.card ≤ (Fintype.card V + 2) / 3

theorem main : H1 → H2 → type_of% @OMA.S_opg_domination_in_cubic_graphs.main := by
  intro h1 h2 V _ _ G _ hreg hcon
  by_cases hH : ∃ (m : ℕ) (c : Fin (m + 1) → V), Function.Bijective c ∧
      ∀ i, G.Adj (c i) (c (i + 1))
  · exact h1 V G hreg hcon hH
  · exact h2 V G hreg hcon hH

end OMA.R_opg_domination_in_cubic_graphs_R1
