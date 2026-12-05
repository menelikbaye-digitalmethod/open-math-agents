import OMAReductions.R_Erdos461_erdos_461_R1

theorem OMA.solution : OMA.R_Erdos461_erdos_461_R1.H2 := fun _ _ _ =>
  Finset.card_pos.2 ((Finset.nonempty_Icc.2 (by omega)).image _)
