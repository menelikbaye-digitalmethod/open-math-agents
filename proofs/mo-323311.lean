import OMAStatements.S_mo_323311
import Mathlib
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_323311.main := by
  intro L _ C _ D _ r F G e
  refine ⟨fun {X Y} f => e.inv.app X ≫ F.map f ≫ e.hom.app Y, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro X
      simp
    · intro X Y Z f g
      simp [Category.assoc]
    · intro X Y h
      change e.inv.app X ≫ (r.op ⋙ F).map h ≫ e.hom.app Y = _
      rw [e.hom.naturality h]
      simp
    · intro X Y f
      simp
  · intro m hm
    funext X Y f
    have h := congrArg (fun k => e.inv.app X ≫ k) (hm.2.2.2 X Y f)
    simpa using h
