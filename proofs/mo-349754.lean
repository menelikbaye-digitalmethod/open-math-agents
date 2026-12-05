import OMAStatements.S_mo_349754
import Mathlib
open CategoryTheory CategoryTheory.Limits OMA.S_mo_349754

theorem OMA.solution : type_of% @OMA.S_mo_349754.main := by
  intro C _ _ M _ hP h
  obtain ⟨S, _, _, hAS, ⟨e⟩⟩ := h
  haveI : Epi S.g := hAS.1.epi_g
  obtain ⟨k, hk⟩ := hP.factors e.hom S.g
  apply hAS.2.1
  exact ⟨⟨e.inv ≫ k, by simp [Category.assoc, hk]⟩⟩
