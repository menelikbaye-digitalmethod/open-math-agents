import OMAReductions.R_mo_397934_R1

open OMA.S_mo_397934
theorem OMA.solution : OMA.R_mo_397934_R1.H3 := by
  intro c v hc
  unfold unit
  rw [norm_smul,smul_smul,Real.norm_eq_abs,abs_of_pos hc]
  simp [mul_inv_rev,hc.ne',mul_assoc]
