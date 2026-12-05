import OMAStatements.S_oeis_a273309
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a273309.main) :=
  fun h ↦ absurd (h.2.2.2.1 5 (by decide)) (by decide +kernel)
