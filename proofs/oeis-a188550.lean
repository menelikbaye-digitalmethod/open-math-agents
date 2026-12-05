import OMAStatements.S_oeis_a188550
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a188550.main) :=
  fun h ↦ absurd (h 208 (by decide)) (by decide +kernel)
