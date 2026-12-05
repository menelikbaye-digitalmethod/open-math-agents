import OMAStatements.S_oeis_a336090

-- Shorter proof: the statement is closed by one automation call.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a336090.main) := by aesop
