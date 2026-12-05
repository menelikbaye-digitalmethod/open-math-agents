import OMAStatements.S_arxiv_2003_08703
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_08703.main := by
  intro R _ τ h h5
  refine ⟨?_, ?_⟩
  · unfold OMA.S_arxiv_2003_08703.gram
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove, Fin.lt_def]
    linear_combination (4 * τ ^ 2 - 4 * τ - 8) * h
  · refine ⟨!![1, 0, τ, 1 - τ; 0, 0, 1 - 2 * τ, τ + 2; 0, 1, 1 - τ, 1 - τ;
      0, 0, τ + 2, -τ - 2], ?_, ?_⟩
    · have hd : (!![1, 0, τ, 1 - τ; 0, 0, 1 - 2 * τ, τ + 2; 0, 1, 1 - τ, 1 - τ;
          0, 0, τ + 2, -τ - 2] : Matrix (Fin 4) (Fin 4) R).det = 5 := by
        rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
        simp [Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove, Fin.lt_def]
        linear_combination (-1 : R) * h
      rw [hd]; exact h5
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [OMA.S_arxiv_2003_08703.gram, OMA.S_arxiv_2003_08703.blocks,
          Matrix.mul_apply, Fin.sum_univ_four] <;>
        first
        | linear_combination
        | linear_combination (-2 : R) * h
        | linear_combination (-1 : R) * h
        | linear_combination (-4 * τ - 6) * h
        | linear_combination (6 * τ + 2) * h
        | linear_combination (-4 * τ - 8) * h
