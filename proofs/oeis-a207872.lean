import OMAStatements.S_oeis_a207872

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a207872.main) := by
  intro h
  have := h 4 (by decide) [true, false, true] rfl rfl rfl
  revert this
  decide +kernel
