import OMAStatements.S_oeis_a286772
-- Credit: @LordMike. Shortened from the proof by @VashaTS.
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a286772.main) := fun H => by
  (have h := H.1 6 (by norm_num); revert h; decide +kernel)
