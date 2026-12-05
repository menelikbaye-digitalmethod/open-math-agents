import OMAStatements.S_oeis_a284940
-- Credit: @LordMike. Shortened from the proof by @VashaTS.
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a284940.main) := fun H => absurd (H.1 8 (by norm_num)) (by decide +kernel)
