import OMAStatements.S_mo_457190
import Mathlib

open OMA.S_mo_457190

theorem OMA.solution : type_of% @OMA.S_mo_457190.main := by
  intro a ha
  refine ⟨fun x y hxy => Real.exp_lt_exp.mpr (by nlinarith), fun x y => ?_⟩
  rw [mul_add, Real.exp_add]
