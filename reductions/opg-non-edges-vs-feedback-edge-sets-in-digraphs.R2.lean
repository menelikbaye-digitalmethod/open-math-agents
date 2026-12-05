import OMAStatements.S_opg_non_edges_vs_feedback_edge_sets_in_digraphs
import Mathlib
/-!
# Reduction opg-non-edges-vs-feedback-edge-sets-in-digraphs.R2: split by the existence of a directed cycle
If `G` has no directed cycle at all, the empty arc set already leaves `G` acyclic and
`4 · 0 ≤ γ(G)`.
* `H1`: digraphs with no directed cycle;
* `H2`: digraphs with a directed cycle (all of length at least `4`): the open core.
-/
-- Credit: @dogaozden
namespace OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R2
open OMA.S_opg_non_edges_vs_feedback_edge_sets_in_digraphs

/-- Acyclic digraphs. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
    (∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c) →
    (∀ (m : ℕ) (c : Fin m → V), ¬ IsDirectedCycle G c) →
    ∃ F : Finset (V × V), (∀ p ∈ F, G.Adj p.1 p.2) ∧
      (∀ (m : ℕ) (c : Fin m → V), ¬ IsDirectedCycle (deleteArcs G F) c) ∧
      4 * F.card ≤ orderedNonEdges G

/-- Digraphs with a directed cycle (the open core). -/
def H2 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
    (∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c) →
    (∃ (m : ℕ) (c : Fin m → V), IsDirectedCycle G c) →
    ∃ F : Finset (V × V), (∀ p ∈ F, G.Adj p.1 p.2) ∧
      (∀ (m : ℕ) (c : Fin m → V), ¬ IsDirectedCycle (deleteArcs G F) c) ∧
      4 * F.card ≤ orderedNonEdges G

theorem main : H1 → H2 → type_of% @OMA.S_opg_non_edges_vs_feedback_edge_sets_in_digraphs.main := by
  intro h1 h2 V _ _ G _ h3
  by_cases hc : ∃ (m : ℕ) (c : Fin m → V), IsDirectedCycle G c
  · exact h2 V G h3 hc
  · push_neg at hc
    exact h1 V G h3 hc

end OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R2
