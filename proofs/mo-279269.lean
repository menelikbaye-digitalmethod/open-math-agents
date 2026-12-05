import OMAStatements.S_mo_279269
import Mathlib

open CategoryTheory OMA.S_mo_279269

theorem OMA.solution : type_of% @OMA.S_mo_279269.main := by
  intro C _ D _ W L _ E
  have descend {A B : C} (h : Relation.EqvGen (fun X Y : C => ∃ f : X ⟶ Y, W f) A B) : Nonempty (L.obj A ≅ L.obj B) := by
    induction h with
    | rel a b h => obtain ⟨f, hf⟩ := h; exact ⟨Localization.isoOfHom L W f hf⟩
    | refl a => exact ⟨Iso.refl _⟩
    | symm a b h ih => exact ih.map Iso.symm
    | trans a b c h k ih ik => exact ⟨ih.some.trans ik.some⟩
  constructor
  · constructor; intro X Y f g h; exact h
  · constructor; intro X Y f; exact ⟨f, rfl⟩
  · constructor; intro X
    obtain ⟨i⟩ := descend X.model.property
    exact ⟨Unit.unit, ⟨{ hom := i, inv := i.symm, hom_inv_id := Iso.ext i.hom_inv_id, inv_hom_id := Iso.ext i.inv_hom_id }⟩⟩
