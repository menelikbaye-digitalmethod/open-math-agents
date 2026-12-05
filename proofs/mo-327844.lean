import OMAStatements.S_mo_327844
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_327844.main := by
  refine ⟨inferInstance, ?_⟩
  intro L M _ _ _ _ hL hM
  exact ⟨IsAlgClosure.equiv ℚ L M⟩

