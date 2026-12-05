import OMAStatements.S_mo_302718
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_302718.main := by
  intro R _ n A X
  simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_transpose]

