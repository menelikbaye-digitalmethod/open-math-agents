import OMAStatements.S_oeis_a071713
-- Credit: @uchiha-asha

/-- The bound fails: `(1, 2, -2)` are distinct nonzero integers with `1 + 32 - 32 = 1`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a071713.main) := fun h => by
  simpa using h 1 2 (-2)
