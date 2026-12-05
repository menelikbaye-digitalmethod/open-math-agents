import OMAStatements.S_oeis_a283713
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a283713.main) := fun H => by
  (have h := H.2 6 (by norm_num); revert h; decide +kernel)
