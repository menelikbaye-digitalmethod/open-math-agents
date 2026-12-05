import OMAStatements.S_mo_105715
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_105715.main := by
  intro K _ _ f h x y
  have H (z : K) : HasFDerivAt f (0 : K →L[ℝ] K) z := by
    simpa using ((h z).hasFDerivAt.restrictScalars ℝ)
  exact is_const_of_fderiv_eq_zero (fun z => (H z).differentiableAt) (fun z => (H z).fderiv) x y
