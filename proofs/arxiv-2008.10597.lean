import OMAStatements.S_arxiv_2008_10597
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_10597.main := by
  intro Q n
  simp only [OMA.S_arxiv_2008_10597.twoIndexQ]
  ring
