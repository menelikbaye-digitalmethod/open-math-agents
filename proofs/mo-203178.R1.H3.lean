import OMAReductions.R_mo_203178_R1

open OMA.S_mo_203178
open MeasureTheory
theorem OMA.solution : OMA.R_mo_203178_R1.H3 := by
  constructor
  · intro a u
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro x _
    positivity
  · intro a x y ha
    unfold ends
    positivity
