import OMAStatements.S_mo_371875
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_371875.main := by
  intro X a b c hab hac
  funext x
  have h1 := congrFun hab (c x)
  have h2 := congrFun hac x
  simp only [Function.comp_apply] at h1 h2 ⊢
  rw [← h1, h2]
