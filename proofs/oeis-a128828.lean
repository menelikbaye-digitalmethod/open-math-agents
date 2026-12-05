import OMAStatements.S_oeis_a128828

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a128828.main) := fun h =>
  absurd (h 17 (by decide)) (by decide +kernel)
