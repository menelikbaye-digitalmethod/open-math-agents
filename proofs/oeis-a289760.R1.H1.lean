import OMAReductions.R_oeis_a289760_R1
import Mathlib

open OMA.S_oeis_a289760

theorem OMA.solution : OMA.R_oeis_a289760_R1.H1 := by
  refine ⟨by norm_num, ?_⟩
  unfold OMA.S_oeis_a289760.HasMissingResidue
  decide
