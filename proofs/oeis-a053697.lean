import OMAStatements.S_oeis_a053697
-- Credit: @LordMike. Shortened from the proof by @VashaTS.
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a053697.main) := fun H => by
  (have h := H.1 9 (by norm_num); revert h; decide +kernel)
