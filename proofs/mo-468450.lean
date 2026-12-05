import OMAStatements.S_mo_468450
import Mathlib


open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_468450.main := by
  intro C _ X Y g hg
  -- Naturality formula for g, obtained by applying hg with the identity on X.
  have key : ∀ (Z : C) (h : Z ⟶ X), g Z h = h ≫ g X (𝟙 X) := by
    intro Z h
    have nat : g Z (h ≫ 𝟙 X) = h ≫ g X (𝟙 X) := hg h (𝟙 X)
    rwa [Category.comp_id] at nat
  -- The witness is g X (𝟙 X).
  refine ⟨g X (𝟙 X), key, ?_⟩
  -- Uniqueness: any f with the property equals g X (𝟙 X).
  intro f hf
  have hX : g X (𝟙 X) = 𝟙 X ≫ f := hf X (𝟙 X)
  rw [Category.id_comp] at hX
  exact hX.symm
