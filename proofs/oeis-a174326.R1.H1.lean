import OMAReductions.R_oeis_a174326_R1

-- Finite verification: all three specified generalized Fermat values are composite.

theorem OMA.solution : OMA.R_oeis_a174326_R1.H1 := by
  intro k hlow hhigh
  interval_cases k <;> norm_num
