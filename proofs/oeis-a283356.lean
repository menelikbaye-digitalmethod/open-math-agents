import OMAStatements.S_oeis_a283356
-- Credit: @LordMike. Shortened from the proof by @justusklocke-cloud.
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a283356.main) := fun H => by
  (have h := H.2.2.2 7 (by norm_num); revert h; decide +kernel)
