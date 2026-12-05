import OMAStatements.S_oeis_a037250
-- Problem oeis-a037250, shorter proof
-- Credit: @yongukpark
-- Proof: grind closes the linear recurrence after unfolding the closed form.

theorem OMA.solution : type_of% @OMA.S_oeis_a037250.main := by
  grind [OMA.S_oeis_a037250.a]
