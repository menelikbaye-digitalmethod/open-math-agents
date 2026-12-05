import OMAStatements.S_mo_191434
import Mathlib
open CategoryTheory OMA.S_mo_191434

theorem OMA.solution : type_of% @OMA.S_mo_191434.main := by
  intro C D T _ _ _ P i j e hl hr
  let E : Gl P ≃ Comma i j :=
    { toFun := fun x => ⟨x.c, x.d, e _ _ x.a⟩
      invFun := fun z => ⟨z.left, z.right, (e _ _).symm z.hom⟩
      left_inv := by intro x; cases x; simp
      right_inv := by intro z; cases z; simp }
  let F : Gl P ⥤ Comma i j :=
    { obj := E
      map := fun {x y} s => ⟨s.l, s.r, (hl s.l y.d y.a).symm.trans ((congrArg (e x.c y.d) s.w).trans (hr x.c s.r x.a))⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  refine ⟨F, E.bijective, ?_, fun _ => rfl, fun s => ⟨HEq.rfl, HEq.rfl⟩⟩
  intro x y
  let H : (x ⟶ y) ≃ (E x ⟶ E y) :=
    { toFun := F.map
      invFun := fun f => ⟨f.left, f.right, (e x.c y.d).injective ((hl f.left y.d y.a).trans (f.w.trans (hr x.c f.right x.a).symm))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact H.bijective
