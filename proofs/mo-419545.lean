import OMAStatements.S_mo_419545
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_419545.main := by
  intro X V _ _ _ h
  obtain ⟨L, hL, hdim⟩ := h
  let z : X := Classical.choice inferInstance
  let p : Sigma V := ⟨z, (0 : V z)⟩
  have hz := hdim p
  rw [hL p] at hz
  have hspan : Submodule.span ℂ ({(0 : V z)} : Set (V z)) = (⊥ : Submodule ℂ (V z)) := by
    simpa using (Submodule.span_singleton_eq_bot (R := ℂ) (M := V z) (x := (0 : V z))).mpr rfl
  rw [show p.2 = (0 : V z) by rfl, hspan, finrank_bot] at hz
  norm_num at hz
