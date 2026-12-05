import OMAReductions.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R2

-- Credit: @parton69. The small-order reduction is due to @dogaozden.
theorem OMA.solution : OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R2.H1 := by
  intro V _ G hTriangleFree hOrder
  refine ⟨∅, by simp only [Finset.card_empty, Nat.cast_zero]; positivity, ?_⟩
  have hDelete : G.deleteEdges ((∅ : Finset (Sym2 V)) : Set (Sym2 V)) = G := by
    rw [Finset.coe_empty, SimpleGraph.deleteEdges_empty]
  rw [hDelete]
  intro v cycle hCycle
  have hLower := hCycle.three_le_length
  have hUpper := hCycle.isPath_tail.length_lt
  rw [SimpleGraph.Walk.length_tail] at hUpper
  have hNotThree : cycle.length ≠ 3 := by
    intro hThree
    obtain ⟨s, hs⟩ := G.is3Clique_iff_exists_cycle_length_three.mpr ⟨v, cycle, hCycle, hThree⟩
    exact hTriangleFree s hs
  have hFour : cycle.length = 4 := by omega
  rw [hFour]
  decide
