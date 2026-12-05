import OMAStatements.S_mo_155365
import Mathlib

open CategoryTheory OMA.S_mo_155365

theorem OMA.solution : type_of% @OMA.S_mo_155365.main := by
  intro C _ F
  refine ⟨⟨?_, ?_⟩, fun X Y => ⟨?_, ?_⟩⟩
  · rintro ⟨a, x⟩ ⟨b, y⟩ h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    try dsimp only at h1
    subst h1
    have h3 := (Grothendieck.mk.inj h2).2
    cases eq_of_heq h3
    rfl
  · rintro ⟨⟨b, ⟨P, f⟩⟩, h⟩
    try dsimp only at h
    subst h
    exact ⟨⟨b, f⟩, rfl⟩
  · rintro ⟨a, φ⟩ ⟨b, ψ⟩ h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    try dsimp only at h1
    subst h1
    have h3 := (Grothendieck.Hom.mk.inj h2).2
    cases eq_of_heq h3
    rfl
  · rintro ⟨⟨b, ⟨B, φ⟩⟩, h⟩
    try dsimp only at h
    subst h
    exact ⟨⟨b, φ⟩, rfl⟩
