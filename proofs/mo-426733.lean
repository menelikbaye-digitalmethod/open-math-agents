import OMAStatements.S_mo_426733
import Mathlib

open OMA.S_mo_426733 in
theorem OMA.solution : type_of% @OMA.S_mo_426733.main := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · refine ⟨196, 728, 2704, rfl, ?_⟩
    unfold IsPartner
    decide +kernel
  · refine ⟨735, 2730, 10140, rfl, ?_⟩
    unfold IsPartner
    decide +kernel
