import OMAStatements.S_oeis_a267157
-- Credit: @LordMike. Shortened from the proof by @VashaTS.
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a267157.main) := fun H => by
  (have h := H.2.1 10 (by norm_num); revert h; decide +kernel)
