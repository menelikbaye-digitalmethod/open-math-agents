import OMAStatements.S_mo_445293
import Mathlib

open OMA.S_mo_445293 Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_445293.main) := by
  intro h
  let A : Mat ℝ := !![0, -1; 1, 0]
  let B : Mat ℝ := !![1, -2; 1, -1]
  let U : Mat ℤ := !![1, 1; 0, 1]
  have hA : A * A = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hB : B * B = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hAB : SameModuliPoint A B := by
    refine ⟨U, Or.inl ?_, ?_⟩
    · norm_num [U, Matrix.det_fin_two]
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [A, B, U, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply]
  have hp := h A B hA hB hAB
  have he := congrArg (fun X : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ =>
    X (Sum.inr 0) (Sum.inr 0)) hp
  norm_num [ProductJ, A, B] at he
