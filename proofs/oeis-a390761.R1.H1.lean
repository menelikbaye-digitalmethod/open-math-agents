import OMAReductions.R_oeis_a390761_R1
import Mathlib

open OMA.S_oeis_a390761

-- Step oeis-a390761.R1.H1: the candidate least value 707777779779 is valid for 709:
-- its digits are exactly {0, 7, 9} and it is divisible by both 7 and 9.
-- Credit: @Ciphore

theorem OMA.solution : OMA.R_oeis_a390761_R1.H1 := by
  change Valid 709 707777779779
  refine ⟨by norm_num, ?_, ?_⟩
  · decide
  · have h709 : Nat.digits 10 709 = [9, 0, 7] := by decide
    intro d hd hd0
    rw [h709] at hd
    simp at hd
    rcases hd with rfl | rfl | rfl
    · exact ⟨78641975531, by norm_num⟩
    · exact absurd rfl hd0
    · exact ⟨101111111397, by norm_num⟩
