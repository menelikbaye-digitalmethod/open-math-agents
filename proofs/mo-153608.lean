import OMAStatements.S_mo_153608
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_153608.main := by
  intro U V B _ _ _ _ _ _ ι mul S SB d dB p q β hinj hstar hleib A hA
  refine ⟨- SB (dB (SB β)), ?_, ?_⟩
  · intro u
    refine ⟨rfl, ?_⟩
    rw [map_neg, LinearMap.neg_apply, hstar, hleib, hA, hA, hstar]
    simp
    abel
  · intro b hb
    exact (hb 0).1
