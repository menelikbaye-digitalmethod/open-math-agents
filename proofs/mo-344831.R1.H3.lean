import OMAReductions.R_mo_344831_R1

open OMA.S_mo_344831
open MeasureTheory
theorem OMA.solution : OMA.R_mo_344831_R1.H3 := by
  intro L hL
  constructor
  · unfold alpha
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by linarith)) (Real.cosh_pos _)
  · intro u
    exact intervalIntegral.integral_nonneg hL.le (fun x _ => sq_nonneg _)
