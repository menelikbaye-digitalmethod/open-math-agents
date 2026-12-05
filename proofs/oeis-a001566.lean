import OMAStatements.S_oeis_a001566

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a001566.main) :=
  fun h => h.1 3 (by decide) 5 (by decide) (by decide)
