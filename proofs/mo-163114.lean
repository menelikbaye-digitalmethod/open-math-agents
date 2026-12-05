import OMAStatements.S_mo_163114

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_163114.main) := by
  intro h
  have t := h (Fin 3) ![![0,0,1],![1,0,0],![1,2,0]] 0
  unfold OMA.S_mo_163114.IsBCL at t
  revert t
  decide
