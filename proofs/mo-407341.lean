import OMAStatements.S_mo_407341
import Mathlib

open OMA.S_mo_407341

theorem OMA.solution : type_of% @OMA.S_mo_407341.main := by
  intro a
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [S, Matrix.det_fin_two]
  · simp [T, Matrix.det_fin_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
      simp [Complex.I_sq]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [T, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [S, T, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
      simp [Complex.I_sq]
