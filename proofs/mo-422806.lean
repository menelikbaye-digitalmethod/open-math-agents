import OMAStatements.S_mo_422806
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_422806.main := by
  intro W A _ belief hm s _ _ p
  let f : Set W →o Set W := ⟨fun q => OMA.S_mo_422806.thresholdBelief belief s (p ∩ q), by
    intro q q' h w ⟨S, hS, hw⟩
    exact ⟨S, hS, fun a ha => hm a (Set.inter_subset_inter_right _ h) (hw a ha)⟩⟩
  exact ⟨OrderHom.lfp f, (OrderHom.map_lfp f).symm⟩
