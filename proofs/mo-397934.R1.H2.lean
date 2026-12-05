import OMAReductions.R_mo_397934_R1

open OMA.S_mo_397934
theorem OMA.solution : OMA.R_mo_397934_R1.H2 := by
  intro s W h hn
  constructor
  · exact ((h.norm ℝ hn).inv (fun x hx => norm_ne_zero_iff.mpr (hn x hx))).smul h
  · intro x hx
    simp [unit,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),norm_ne_zero_iff.mpr (hn x hx)]
