import OMAReductions.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R2

open OMA.S_opg_non_edges_vs_feedback_edge_sets_in_digraphs

theorem OMA.solution : OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R2.H1 := by
  intro V _ _ G _ _ hacyc
  refine ⟨∅, by simp, fun m c hc => hacyc m c ⟨hc.1, hc.2.1, fun i => (hc.2.2 i).1⟩, by simp⟩
