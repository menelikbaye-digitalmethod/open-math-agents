import OMAStatements.S_mo_163004

/-- The competing values are 7^7 and 65,536. -/
theorem OMA.solution : type_of% @OMA.S_mo_163004.main := by
  intro h
  have witness := h 2 3 3 7 2 2
  revert witness
  decide
