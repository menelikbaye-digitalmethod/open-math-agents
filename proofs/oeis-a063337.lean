import OMAStatements.S_oeis_a063337

theorem OMA.solution : type_of% @OMA.S_oeis_a063337.main := by
  intro n hn
  unfold OMA.S_oeis_a063337.a
  rw [if_neg (by omega)]
