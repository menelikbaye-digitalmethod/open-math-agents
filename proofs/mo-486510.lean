import OMAStatements.S_mo_486510

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_486510.main) := by
  intro h
  specialize h 6 1 1 3
  revert h
  decide +kernel
