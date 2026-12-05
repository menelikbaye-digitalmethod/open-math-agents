import OMAStatements.S_arxiv_2504_13783
import Mathlib

open OMA.S_arxiv_2504_13783 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_13783.main := by
  refine ⟨fun x y z => ?_, ?_⟩
  · ext i; fin_cases i <;> simp [restrictedPolynomials, coefficientRows, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  · have h := Matrix.linearIndependent_rows_of_det_ne_zero (A := coefficientRows) (by
      rw [Matrix.det_fin_three]; simp [coefficientRows]; norm_num)
    exact h
