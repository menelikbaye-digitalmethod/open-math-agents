import OMAStatements.S_mo_76036
import Mathlib

open OMA.S_mo_76036

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_76036.main := by
  intro M l h
  rw [Matrix.charpoly_fin_two] at h
  have h0 := congrArg (fun p => Polynomial.coeff p 0) h
  have h1 := congrArg (fun p => Polynomial.coeff p 1) h
  simp only [coeff_add, coeff_sub, coeff_C, coeff_X_pow, coeff_C_mul, coeff_X, mul_sub, sub_mul,
    coeff_mul_X, coeff_mul_C] at h0 h1
  norm_num at h0 h1
  rw [Matrix.det_fin_two, Matrix.trace_fin_two] at *
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [hu, Finset.prod_pair (by decide)]
  simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne _ (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.diagonal_apply_ne _ (show (1 : Fin 2) ≠ 0 by decide), Equiv.Perm.one_apply,
    Equiv.swap_apply_left, Equiv.swap_apply_right, sub_zero]
  have e11 : M 1 1 = l 0 + l 1 - M 0 0 := by linear_combination -h1
  rw [e11]
  have e01 : M 0 1 * M 1 0 = M 0 0 * (l 0 + l 1 - M 0 0) - l 0 * l 1 := by
    rw [← e11]; linear_combination -h0
  rw [e01]
  ring
