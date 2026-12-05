import OMAStatements.S_mo_191457
import Mathlib

open OMA.S_mo_191457

theorem OMA.solution : type_of% @OMA.S_mo_191457.main := by
  refine ⟨by ring, ?_, fun q => by nlinarith [sq_nonneg (q - 1 / 2)]⟩
  rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_one]
  norm_num
