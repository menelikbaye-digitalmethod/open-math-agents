import OMAStatements.S_mo_89658
import Mathlib

open OMA.S_mo_89658

theorem OMA.solution : type_of% @OMA.S_mo_89658.main := by
  intro m n A j
  rw [Matrix.mulVec_single_one]
  constructor
  · intro h i
    exact congrFun h i
  · intro h
    funext i
    exact h i
