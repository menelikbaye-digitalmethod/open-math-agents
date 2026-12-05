import OMAStatements.S_oeis_a000695
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a000695.main) :=
  fun h ↦ absurd (h 3 (by decide) 4) (by decide +kernel)
