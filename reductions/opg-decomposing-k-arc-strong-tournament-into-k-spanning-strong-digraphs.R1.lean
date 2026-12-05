import OMAStatements.S_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs

-- Reduction opg-decomposing-k-arc-strong-tournament-into-k-spanning-strong-digraphs.R1 of Decomposing k-arc-strong tournament into k spanning strong digraphs
-- Credit: @kaitsbox37-pixel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Bang-Jensen–Yeo: split by the arc-connectivity `k`

* `k = 1` is proved in this file. Deleting no arcs from a `1`-arc-strong digraph leaves it
  strong, and with a single class the class digraph has the same arcs.
* `H1` is `k = 2`. Bang-Jensen and Yeo (Combinatorica 24, 2004) proved that a `2`-arc-strong
  semicomplete digraph has two arc-disjoint spanning strong subdigraphs, with one exception on
  four vertices which is not a tournament. Leftover arcs can join either class.
* `H2` is `k ≥ 3`, the open part of the conjecture.

The two hypotheses are independent: `k`-arc-strong is a different assumption for each `k`, and
the number of classes changes with it.
-/

namespace OMA.R_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs_R1

open OMA.S_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs

/-- The case `k = 2`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : Digraph V), IsTournament G → IsKArcStrong G 2 →
    ∃ col : V → V → Fin 2, ∀ i : Fin 2,
      IsStrong ({ Adj := fun u v => G.Adj u v ∧ col u v = i } : Digraph V)

/-- The cases `k ≥ 3`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : Digraph V) (k : ℕ), 3 ≤ k → IsTournament G →
    IsKArcStrong G k →
    ∃ col : V → V → Fin k, ∀ i : Fin k,
      IsStrong ({ Adj := fun u v => G.Adj u v ∧ col u v = i } : Digraph V)

/-- The case `k = 1`: a single class, the whole digraph. -/
lemma k_one (V : Type) (G : Digraph V) (h : IsKArcStrong G 1) :
    ∃ col : V → V → Fin 1, ∀ i : Fin 1,
      IsStrong ({ Adj := fun u v => G.Adj u v ∧ col u v = i } : Digraph V) := by
  refine ⟨fun _ _ => 0, fun i u v => ?_⟩
  have hs := h ∅ (by simp) u v
  induction hs with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail ⟨hbc.1, Subsingleton.elim _ _⟩

theorem main : H1 → H2 →
    type_of% @OMA.S_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs.main := by
  intro h1 h2 V _ G k hk hT hS
  have hcases : k = 1 ∨ k = 2 ∨ 3 ≤ k := by omega
  rcases hcases with rfl | rfl | hk3
  · exact k_one V G hS
  · exact h1 V G hT hS
  · exact h2 V G k hk3 hT hS

end OMA.R_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs_R1
