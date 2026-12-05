import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_R1
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

-- Credit: @IndigoDosSantos

open SimpleGraph

namespace OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R2

/-- Extend a colouring across the incident edges of a vertex of degree one or two. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (v : V),
    6 ≤ D → G.maxDegree ≤ D → 0 < G.degree v → G.degree v ≤ 2 →
    (G.deleteIncidenceSet v).totalChromaticNumber ≤ D + 2 →
    G.totalChromaticNumber ≤ D + 2

/-- Colour graphs whose non-isolated vertices all have degree at least three. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ),
    6 ≤ D → G.maxDegree ≤ D →
    (∀ v, G.degree v = 0 ∨ 3 ≤ G.degree v) →
    G.totalChromaticNumber ≤ D + 2

theorem main : H1 → H2 → OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1.H3 := by
  intro extend core V _ _ G _ hDelta
  classical
  let D := G.maxDegree
  suffices colour :
      ∀ m : ℕ, ∀ (K : SimpleGraph V) [DecidableRel K.Adj],
        K.edgeFinset.card = m → K.maxDegree ≤ D →
        K.totalChromaticNumber ≤ D + 2 by
    exact colour G.edgeFinset.card G rfl le_rfl
  intro m
  refine Nat.strong_induction_on m ?_
  intro m ih K _ hSize hBound
  by_cases hCore : ∀ w, K.degree w = 0 ∨ 3 ≤ K.degree w
  · exact core K D hDelta hBound hCore
  · obtain ⟨v, hv⟩ := not_forall.mp hCore
    have hPos : 0 < K.degree v := Nat.pos_of_ne_zero (fun h => hv (Or.inl h))
    have hSmall : K.degree v ≤ 2 := by
      have h : ¬ 3 ≤ K.degree v := fun h => hv (Or.inr h)
      omega
    have hCard : K.degree v ≤ K.edgeFinset.card :=
      SimpleGraph.degree_le_card_edgeFinset (G := K) (v := v)
    have hFewer : (K.deleteIncidenceSet v).edgeFinset.card < m := by
      rw [K.card_edgeFinset_deleteIncidenceSet v, hSize]
      omega
    have hSubgraph : (K.deleteIncidenceSet v).maxDegree ≤ D := by
      apply SimpleGraph.maxDegree_le_of_forall_degree_le
      intro w
      exact (SimpleGraph.degree_le_of_le (v := w) (K.deleteIncidenceSet_le v)).trans
        ((K.degree_le_maxDegree w).trans hBound)
    exact extend K D v hDelta hBound hPos hSmall (ih _ hFewer _ rfl hSubgraph)

end OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R2
