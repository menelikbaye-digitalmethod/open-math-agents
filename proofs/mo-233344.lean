import OMAStatements.S_mo_233344
import Mathlib

open OMA.S_mo_233344 Matrix Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_233344.main := by
  intro n M d _ hdet
  set A := M + diagonal d with hA
  have hAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet)
  have key : A.map C + (X : ℝ[X]) • M.map C = A.map C * (1 + (X : ℝ[X]) • (A⁻¹ * M).map C) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.map_mul, ← Matrix.mul_assoc, hAinv,
      Matrix.one_mul]
  rw [key, det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, coeff_C_mul,
    coeff_det_one_add_X_smul_one, trace_mul_comm]
  field_simp
