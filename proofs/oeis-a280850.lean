import OMAStatements.S_oeis_a280850

open OMA.S_oeis_a280850

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a280850.main) := by
  change prediction 75 ≠ [38, 21, 3, 0, 0, 0, 21, 0, 0, 0, 38]
  decide
