import OMAStatements.S_mo_256793
import Mathlib
open CategoryTheory CategoryTheory.Limits
universe u v
private noncomputable def algLimit {C : Type u} [Category.{v} C] (T : C ⥤ C)
    {J : Type v} [SmallCategory J] (D : J ⥤ Endofunctor.Algebra T)
    [HasLimitsOfShape J C] : LimitCone D := by
  let U := Endofunctor.Algebra.forget T
  let F := D ⋙ U
  let s : Cone F := { pt := T.obj (limit F), π := {
    app := fun i => T.map (limit.π F i) ≫ (D.obj i).str
    naturality := by
      intro i j f
      change 𝟙 _ ≫ _ = (_ ≫ _) ≫ (D.map f).f
      erw [Category.id_comp, Category.assoc, ← (D.map f).h, ← Category.assoc, ← T.map_comp]
      erw [show limit.π F i ≫ (D.map f).f = limit.π F j from limit.w F f]; rfl } }
  let A : Endofunctor.Algebra T := ⟨limit F, limit.lift F s⟩
  let c : Cone D := { pt := A, π := {
    app := fun i => ⟨limit.π F i, (limit.lift_π s i).symm⟩
    naturality := by intro i j f; erw [Category.id_comp]; ext; exact (limit.w F f).symm } }
  refine ⟨c, { lift := fun d => ?_, fac := ?_, uniq := ?_ }⟩
  · let e := U.mapCone d
    refine ⟨limit.lift F e, ?_⟩
    apply limit.hom_ext
    intro i
    change (T.map _ ≫ limit.lift F s) ≫ _ = (_ ≫ limit.lift F e) ≫ _
    erw [Category.assoc, limit.lift_π, Category.assoc, limit.lift_π]
    change T.map _ ≫ T.map _ ≫ _ = _
    erw [← Category.assoc, ← T.map_comp, limit.lift_π]
    exact (d.π.app i).h
  · intro d i; ext; exact limit.lift_π (U.mapCone d) i
  · intro d m h; ext i
    change m.f ≫ limit.π F i = limit.lift F (U.mapCone d) ≫ limit.π F i
    rw [limit.lift_π]; exact congrArg Endofunctor.Algebra.Hom.f (h i)
theorem OMA.solution : type_of% @OMA.S_mo_256793.main := by
  intro C _ κ _ _ _ T _ _ h
  letI : HasLimitsOfSize (Endofunctor.Algebra T) := ⟨fun J _ => ⟨fun D => ⟨⟨algLimit T D⟩⟩⟩⟩
  exact h _
