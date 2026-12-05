import OMAStatements.S_oeis_a064386

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a064386.main) := by
  intro h
  have h0 := h.2.2 1
  revert h0
  decide +kernel
