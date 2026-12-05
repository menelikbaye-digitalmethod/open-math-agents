import OMAStatements.S_oeis_a221701

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a221701.main) := by
  intro h
  have hw := h 5
  revert hw
  decide +kernel
