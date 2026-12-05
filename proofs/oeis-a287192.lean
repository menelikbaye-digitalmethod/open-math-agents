import OMAStatements.S_oeis_a287192
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a287192.main) := fun H => by
  (have h := H.2.2.2 6 (by norm_num); revert h; decide +kernel)
