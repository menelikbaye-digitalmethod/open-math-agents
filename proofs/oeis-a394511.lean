import OMAStatements.S_oeis_a394511

-- Shorter proof: the statement is closed by one automation call.
theorem OMA.solution : type_of% @OMA.S_oeis_a394511.main := by grind [OMA.S_oeis_a394511.a]
