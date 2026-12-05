import OMAReductions.R_oeis_a037071_R1

theorem OMA.solution : OMA.R_oeis_a037071_R1.H2 := by
  intro n p q hp hq
  rcases Nat.lt_trichotomy p q with h | h | h
  · exact absurd hp.2.1 (hq.2.2 p h hp.1)
  · exact h
  · exact absurd hq.2.1 (hp.2.2 q h hq.1)
