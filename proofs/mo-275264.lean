import OMAStatements.S_mo_275264
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_275264.main := by
  classical
  intro B _ b L hc
  constructor
  · intro h
    let p : ∀ x, b ⟶ x := fun x => (hc x).some
    let e : ∀ x, L.obj x ≅ L.obj b := fun x => (L.mapIso (asIso (p x))).symm
    refine ⟨NatIso.ofComponents e ?_⟩
    intro x y f
    change L.map f ≫ L.map (inv (p y)) = L.map (inv (p x)) ≫ 𝟙 _
    simp only [Category.comp_id]
    apply (cancel_epi (L.map (p x))).mp
    rw [← L.map_comp, ← L.map_comp, ← L.map_comp]
    rw [h, h]
  · rintro ⟨e⟩ p
    have hn := e.hom.naturality p
    change L.map p ≫ e.hom.app b = e.hom.app b ≫ 𝟙 _ at hn
    apply (cancel_mono (e.hom.app b)).mp
    simpa using hn
