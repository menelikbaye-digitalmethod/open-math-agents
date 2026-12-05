import OMAStatements.S_oeis_a101918
import Mathlib

open PowerSeries OMA.S_oeis_a101918 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a101918.main) := fun h => by
  have := congrArg (coeff 73) h
  simp [mul_add, series, coeff_mul_X_pow', coeff_succ_mul_X, coeff_X_pow] at this
  revert this
  decide +kernel
