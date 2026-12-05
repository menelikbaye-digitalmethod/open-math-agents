import OMAStatements.S_oeis_a322859

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a322859.main) :=
  fun h => (by decide : ¬ 1 ≤ 0) ((h.2.1 1 (by decide)).2)
