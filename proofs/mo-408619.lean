import OMAStatements.S_mo_408619
import Mathlib

open OMA.S_mo_408619

theorem OMA.solution : type_of% @OMA.S_mo_408619.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [A]
  · intro i j h; fin_cases i <;> fin_cases j <;> simp_all [A]
  · intro i; fin_cases i <;> simp [A, Finset.filter_ne', Fin.sum_univ_two]
  · simp [A, Matrix.det_fin_two]
