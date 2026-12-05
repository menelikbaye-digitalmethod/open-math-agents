import OMAStatements.S_oeis_a196200

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a196200.main) := by
  exact fun h => absurd (h 39270 (by decide)) (by decide +kernel)
