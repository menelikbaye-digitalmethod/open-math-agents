import OMAStatements.S_oeis_a265382

open OMA.S_oeis_a265382 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a265382.main) := fun h => by
  have := h.2.2.2.1 5 (by omega)
  revert this
  decide
