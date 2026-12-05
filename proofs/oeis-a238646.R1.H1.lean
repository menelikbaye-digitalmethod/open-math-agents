import OMAReductions.R_oeis_a238646_R1

theorem OMA.solution : OMA.R_oeis_a238646_R1.H1 := by
  unfold OMA.R_oeis_a238646_R1.H1
  intro n hn hnle
  interval_cases n <;> decide +kernel
