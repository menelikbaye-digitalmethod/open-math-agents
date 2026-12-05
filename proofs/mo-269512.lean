import OMAStatements.S_mo_269512
import Mathlib
open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_269512.main := by
  intro B _ h C _ J
  obtain ⟨F, hF, hA⟩ := h
  letI := hF
  letI := hA
  haveI : (Functor.const Cᵒᵖ (C := Type _)).IsLeftAdjoint :=
    (constLimAdj (J := Cᵒᵖ)).isLeftAdjoint
  refine ⟨F ⋙ constantSheaf J _, ?_, ?_⟩ <;> unfold constantSheaf <;> infer_instance
