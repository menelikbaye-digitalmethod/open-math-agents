import OMAReductions.R_oeis_a241100_R1

theorem OMA.solution : OMA.R_oeis_a241100_R1.H2 := by
  intro n p q hp hq
  exact le_antisymm (hp.2 hq.1) (hq.2 hp.1)
