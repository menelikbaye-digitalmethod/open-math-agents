import OMAStatements.S_oeis_a284180
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a284180.main) := fun H => by
  (have h := H.2 5 (by norm_num); revert h; decide +kernel)
