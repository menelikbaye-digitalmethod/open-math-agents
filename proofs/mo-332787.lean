import OMAStatements.S_mo_332787
import Mathlib
open CategoryTheory OMA.S_mo_332787
universe u
private theorem reflect : Nonempty (Reflective sep.{u}.ι) := by
  haveI : sep.{u}.ι.EssSurj := ⟨fun X => by
    let Y : Obj := { X with J := ⊥ }
    have hy : sep Y := by
      intro U S h x y H
      have hs : S = ⊤ := h
      have e := H U (𝟙 U) (by simp [hs])
      simpa using e
    exact ⟨⟨Y,hy⟩, ⟨{ hom := (⟨𝟭 _, 𝟙 _⟩ : Hom Y X), inv := (⟨𝟭 _, 𝟙 _⟩ : Hom X Y) }⟩⟩⟩
  haveI : sep.{u}.ι.IsEquivalence := { }
  exact ⟨{ L := sep.ι.asEquivalence.inverse, adj := sep.ι.asEquivalence.symm.toAdjunction }⟩

theorem OMA.solution : type_of% @OMA.S_mo_332787.main := by
  exact reflect
