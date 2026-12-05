import OMAReductions.R_oeis_a070542_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a070542_R1_H2_R1.H1 := by
  intro n h1 h49 h
  interval_cases n <;> first | exact absurd h (by decide +kernel) | simp
