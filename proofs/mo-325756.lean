import OMAStatements.S_mo_325756
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_325756.main := by
  intro K L M _ _ _ _ _ hL hM
  exact ⟨IsAlgClosure.equiv K L M⟩
