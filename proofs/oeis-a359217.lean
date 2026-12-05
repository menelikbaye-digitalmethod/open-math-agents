import OMAStatements.S_oeis_a359217

open OMA.S_oeis_a359217 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a359217.main) :=
  fun h => (by decide : (walk 1).2 ≠ claimed 1) (h 1)
