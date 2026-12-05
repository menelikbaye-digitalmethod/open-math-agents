import OMAStatements.S_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs

/-!
# Arc-disjoint directed cycles in regular digraphs: split off degrees `k ≤ 1`

H1 is the case `k ≤ 1`. For `k = 0` no cycle is required (`C(1, 2) = 0`). For `k = 1` one cycle is
required (`C(2, 2) = 1`): the out-neighbour map `f` of a `1`-regular loopless digraph is a function
on a finite set, so some vertex `w` is periodic, and `w, f w, …, f^(p-1) w` with `p` the minimal
period (`p ≥ 2`, as there are no loops) is a directed cycle.
H2 is the remaining case `k ≥ 2`.
-/

-- Credit: @dogaozden

namespace OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2

open OMA.S_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs

/-- Degrees `k ≤ 1`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ), k ≤ 1 →
    (∀ v, ¬ G.Adj v v) →
    (∀ v, (Finset.univ.filter (fun w => G.Adj v w)).card = k) →
    (∀ v, (Finset.univ.filter (fun w => G.Adj w v)).card = k) →
    ∃ (len : Fin ((k + 1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))

/-- The remaining case: degrees `k ≥ 2`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ), 2 ≤ k →
    (∀ v, ¬ G.Adj v v) →
    (∀ v, (Finset.univ.filter (fun w => G.Adj v w)).card = k) →
    (∀ v, (Finset.univ.filter (fun w => G.Adj w v)).card = k) →
    ∃ (len : Fin ((k + 1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))

theorem main : H1 → H2 →
    type_of% @OMA.S_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs.main := by
  intro h1 h2 V _ _ _ G _ k
  by_cases hk : k ≤ 1
  · exact h1 V G k hk
  · exact h2 V G k (by omega)

end OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2
