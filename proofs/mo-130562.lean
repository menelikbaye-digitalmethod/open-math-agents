import OMAStatements.S_mo_130562
import Mathlib

open OMA.S_mo_130562

theorem OMA.solution : type_of% @OMA.S_mo_130562.main := by
  intro n A _ h α
  rcases h with h | h
  · rw [h]
  · rw [h, ← Matrix.det_transpose, Matrix.transpose_submatrix]
