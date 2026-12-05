import OMAStatements.S_oeis_a290195

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a290195.main) :=
  fun h => absurd (h.2.1 4 (by decide) rfl) (by decide +kernel)
