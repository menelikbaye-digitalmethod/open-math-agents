import OMAStatements.S_mo_81560

open OMA.S_mo_81560
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_81560.main := by
  intro ι _ _ K hK
  unfold packed weights
  rw [← Matrix.fromBlocks_diagonal, Matrix.fromCols_mul_fromBlocks,
    Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]
  rw [← Matrix.smul_one_eq_diagonal, ← Matrix.smul_one_eq_diagonal]
  simp only [Matrix.mul_zero, zero_add, add_zero,
    Matrix.mul_smul, Matrix.mul_one, Matrix.transpose_add, Matrix.transpose_sub,
    Matrix.transpose_one, hK, Matrix.smul_mul, add_mul, sub_mul, mul_add, mul_sub,
    Matrix.one_mul]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  ring
