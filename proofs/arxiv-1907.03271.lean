import OMAStatements.S_arxiv_1907_03271
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_03271.main := by
  intro a b c d e f g h ha _ _ _ _ _ _ hh
  unfold OMA.S_arxiv_1907_03271.titsThree
  nlinarith [mul_nonneg ha hh, sq_nonneg (2*a - 2*h + e+f+g-b-c-d), sq_nonneg (b-g), sq_nonneg (c-f), sq_nonneg (d-e), sq_nonneg (b+g-c-f), sq_nonneg (b+g-d-e), sq_nonneg (c+f-d-e)]
