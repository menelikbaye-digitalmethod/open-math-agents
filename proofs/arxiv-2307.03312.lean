import OMAStatements.S_arxiv_2307_03312
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_03312.main := by
  intro R _ b11 b12 b13 b22 b23 b33 p0 p1 p2
  rw [Matrix.det_fin_two]
  simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  ring
