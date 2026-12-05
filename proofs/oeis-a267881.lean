import OMAStatements.S_oeis_a267881
-- Credit: @LordMike. Shortened from the proof by @VashaTS.
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a267881.main) := fun H => by
  exact absurd (H.1 5 (by norm_num)) (by decide +kernel)
