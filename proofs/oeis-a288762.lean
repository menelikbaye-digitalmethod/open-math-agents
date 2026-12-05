import OMAStatements.S_oeis_a288762
-- Credit: @LordMike. Shortened from the proof by @romechenko.
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288762.main) := fun H => by
  (have h := H.2.2.2 6 (by norm_num); revert h; decide +kernel)
