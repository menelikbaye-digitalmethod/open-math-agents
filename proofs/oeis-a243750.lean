import OMAStatements.S_oeis_a243750

open OMA.S_oeis_a243750 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a243750.main) := by
  intro h
  exact (by decide +kernel : ¬ count 1070 < count 1073)
    (((h 1073 (by decide)).2 (by decide)) 1070 (by decide) (by decide))
