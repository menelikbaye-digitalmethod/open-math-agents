import OMAStatements.S_opg_odd_cycle_transversal_in_triangle_free_graphs

/-!
Split off triangle-free graphs with a large core that admits a homomorphism
to the five-cycle. Every vertex outside the core may have core neighbors in
at most one part. The at-most-8/29 exceptional vertex proportion allows
deleting all edges induced by the exceptional vertices. Their Mantel bound
is paid by the difference between the squares of the full and core orders.
The core parts have no lower size bound and edges between adjacent parts may
be missing.
-/

open Finset SimpleGraph
open scoped BigOperators

namespace OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R4

private def cycleAdjacent (i j : Fin 5) : Prop := j = i + 1 ∨ i = j + 1

/-- A five-cycle core with single-part attachments and a bounded exceptional set. -/
private def HasCore {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ (label : V → Option (Fin 5)) (attachment : V → Fin 5),
    (∀ u v i j, label u = some i → label v = some j → G.Adj u v → cycleAdjacent i j) ∧
    (∀ u v j, label u = none → label v = some j → G.Adj u v → j = attachment u) ∧
    29 * Nat.card {v // label v = none} ≤ 8 * Fintype.card V

/-- Graphs possessing the five-cycle core. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 → HasCore G →
    ∃ S : Finset (Sym2 V), (S.card : ℝ) ≤ (Fintype.card V : ℝ)^2 / 25 ∧
      ∀ (v : V) (c : (G.deleteEdges (S : Set (Sym2 V))).Walk v v),
        c.IsCycle → Even c.length

/-- Graphs without the five-cycle core. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 → ¬ HasCore G →
    ∃ S : Finset (Sym2 V), (S.card : ℝ) ≤ (Fintype.card V : ℝ)^2 / 25 ∧
      ∀ (v : V) (c : (G.deleteEdges (S : Set (Sym2 V))).Walk v v),
        c.IsCycle → Even c.length

theorem main : H1 → H2 → type_of% @OMA.S_opg_odd_cycle_transversal_in_triangle_free_graphs.main := by
  intro h1 h2 V _ G hG
  by_cases h : HasCore G
  · exact h1 V G hG h
  · exact h2 V G hG h

end OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R4
