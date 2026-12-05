import OMAStatements.S_oeis_a386368
theorem OMA.solution : type_of% @OMA.S_oeis_a386368.main :=
  fun h ↦ absurd (h 3 le_rfl) (by decide +kernel)
