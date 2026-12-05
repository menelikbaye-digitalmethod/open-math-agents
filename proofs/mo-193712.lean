import OMAStatements.S_mo_193712
import Mathlib

open OMA.S_mo_193712

theorem OMA.solution : type_of% @OMA.S_mo_193712.main := by
  intro n G H j h
  calc (G.image fun g => g j).card ≤ (H.image fun g => g j).card := by
        apply Finset.card_le_card
        intro a ha
        simp only [Finset.mem_image] at ha ⊢
        obtain ⟨g, hg, rfl⟩ := ha
        obtain ⟨h, hh, e⟩ := h g hg
        exact ⟨h, hh, e⟩
    _ ≤ H.card := Finset.card_image_le
