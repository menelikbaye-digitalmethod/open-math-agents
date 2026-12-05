import OMAStatements.S_mo_496981
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_496981.main := by
  intro C _ G _ _ _ identify
  let K : Subgroup G := Subgroup.connectedComponentOfOne G
  let P : ∀ X Y : C, (X ⟶ Y) → Prop := fun X Y f =>
    ∃ (h : X = Y) (a : Aut X), identify X a ∈ K ∧ f = a.hom ≫ eqToHom h
  have loop (X : C) (a : Aut X) : P X X a.hom ↔ identify X a ∈ K := by
    constructor
    · rintro ⟨h, b, hb, hab⟩
      have e : a = b := Iso.ext (by simpa using hab)
      simpa [e] using hb
    · intro ha
      exact ⟨rfl, a, ha, by simp⟩
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro X
    exact (loop X 1).2 (by simp)
  · rintro X Y Z f g ⟨h, a, ha, rfl⟩ ⟨h', b, hb, rfl⟩
    subst Y
    subst Z
    refine ⟨rfl, b * a, ?_, ?_⟩
    · simpa using K.mul_mem hb ha
    · simp only [eqToHom_refl, Category.comp_id]
      rfl
  · rintro X Y f ⟨h, a, ha, rfl⟩
    subst Y
    refine ⟨rfl, a⁻¹, ?_, ?_⟩
    · simpa using K.inv_mem ha
    · simp only [eqToHom_refl, Category.comp_id, Groupoid.inv_eq_inv]
      change inv a.hom = a.inv
      calc
        inv a.hom = inv a.hom ≫ (a.hom ≫ a.inv) := by rw [a.hom_inv_id, Category.comp_id]
        _ = a.inv := by rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  · exact loop
