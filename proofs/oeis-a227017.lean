import OMAStatements.S_oeis_a227017
-- Credit: @LordMike. Shortened from the proof by @ali-hamdan-007.
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a227017.main) := fun H => by
  (have h := H.1 1 (by norm_num); revert h; decide +kernel)
