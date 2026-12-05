import OMAStatements.S_mo_366373
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_366373.main := by
  intro m A B K hAB hK
  constructor
  · intro h
    rw [← h, Matrix.nonsing_inv_nonsing_inv _ hAB]
    abel
  · intro h
    have e : A + B = K⁻¹ := by
      rw [h]
      abel
    rw [e, Matrix.nonsing_inv_nonsing_inv _ hK]
