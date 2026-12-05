import OMAStatements.S_oeis_a019459

open OMA.S_oeis_a019459 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a019459.main) := by
  intro h
  simpa [P, Q] using congrArg constantCoeff h
