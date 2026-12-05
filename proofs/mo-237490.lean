import OMAStatements.S_mo_237490
import Mathlib

open OMA.S_mo_237490

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_237490.main) := by
  intro H
  let d : Fin 2 → ℝ := ![2, 3]
  let U : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, Complex.I]
  let V : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, 1]
  have hd : ∀ j, 1 < d j := by
    intro j
    fin_cases j <;> norm_num [d]
  have hU : U * U.conjTranspose = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two]
  have hV : V * V.conjTranspose = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply, Fin.sum_univ_two]
  have hchar : U.charpoly = V.charpoly := by
    simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two, U, V]
    ring
  have hres := congrArg (Polynomial.eval 0) (H 2 d hd U V hU hV hchar)
  simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two, weighted, d, U, V] at hres
  have him := congrArg Complex.im hres
  norm_num at him
