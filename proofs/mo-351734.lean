import OMAStatements.S_mo_351734
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_351734.main := by
  intro F E _ _ _ _ α
  refine ⟨minpoly.natDegree_le α, ?_⟩
  have hi : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  rw [← IntermediateField.adjoin.finrank hi]
  exact ⟨_, (Module.finrank_mul_finrank F (IntermediateField.adjoin F {α}) E).symm⟩
