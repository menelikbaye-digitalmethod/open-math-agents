import OMAStatements.S_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs

/-!
# Arc-disjoint directed cycles in regular digraphs: split off symmetric digraphs

H1 is the case of symmetric digraphs (every arc has its reverse). Then each edge `{u, v}` of
the underlying graph gives the directed `2`-cycle `u → v → u`, and distinct edges give
arc-disjoint cycles. The underlying graph is `k`-regular on `n ≥ k + 1` vertices, so by the
handshake lemma it has `nk/2 ≥ (k + 1)k/2 = C(k + 1, 2)` edges.
H2 is the remaining case: some arc has no reverse.
-/

-- Credit: @dogaozden

namespace OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R1

open OMA.S_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs

/-- Symmetric digraphs. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ),
    (∀ v, ¬ G.Adj v v) →
    (∀ v, (Finset.univ.filter (fun w => G.Adj v w)).card = k) →
    (∀ v, (Finset.univ.filter (fun w => G.Adj w v)).card = k) →
    (∀ u v, G.Adj u v → G.Adj v u) →
    ∃ (len : Fin ((k + 1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))

/-- The remaining case: some arc has no reverse. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ),
    (∀ v, ¬ G.Adj v v) →
    (∀ v, (Finset.univ.filter (fun w => G.Adj v w)).card = k) →
    (∀ v, (Finset.univ.filter (fun w => G.Adj w v)).card = k) →
    (∃ u v, G.Adj u v ∧ ¬ G.Adj v u) →
    ∃ (len : Fin ((k + 1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))

theorem main : H1 → H2 → type_of% @OMA.S_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs.main := by
  intro h1 h2 V _ _ _ G _ k hl ho hi
  by_cases h : ∀ u v, G.Adj u v → G.Adj v u
  · exact h1 V G k hl ho hi h
  · push_neg at h
    exact h2 V G k hl ho hi h

end OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R1
