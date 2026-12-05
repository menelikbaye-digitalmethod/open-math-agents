import OMAStatements.S_mo_314096
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_314096.main) := by
  intro h
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; -2, 1]
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
  have hnorm : A.transpose * A = A * A.transpose := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hAp : (A + A.transpose).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · unfold Matrix.IsHermitian
      ext i j; fin_cases i <;> fin_cases j <;> simp [A]
    · simp [A, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hPP : P * P = P := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  have hPt : P.transpose = P := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P]
  have hneg := (h 2 A hnorm hAp P hPP hPt).dotProduct_mulVec_nonneg ![1, -2]
  simp [A, P, dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two] at hneg
  norm_num at hneg
