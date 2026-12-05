import OMAStatements.S_mo_203703
import Mathlib

namespace OMA.W294

open CategoryTheory Bicategory Limits MonoidalCategory

structure Pt : Type 1 where
  mk ::

structure One : Type where
  mk ::

theorem bool_all {p : Bool → Prop} (h0 : p false) (h1 : p true) : ∀ b, p b
  | false => h0
  | true => h1

instance oneCat : Category.{0} One where
  Hom := fun _ _ => Bool
  id := fun _ => false
  comp := fun a b => xor a b
  id_comp := fun a => by cases a <;> rfl
  comp_id := fun a => by cases a <;> rfl
  assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl

instance bic : Bicategory.{0, 0} Pt where
  Hom _ _ := One
  id _ := One.mk
  comp _ _ := One.mk
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := ⟨false, false, rfl, rfl⟩
  leftUnitor _ := ⟨false, false, rfl, rfl⟩
  rightUnitor _ := ⟨false, false, rfl, rfl⟩
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by intro _ _ _ _ η; revert η; exact bool_all rfl rfl
  comp_whiskerLeft := by intro _ _ _ _ _ _ _ _ η; revert η; exact bool_all rfl rfl
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by intro _ _ _ _ η; revert η; exact bool_all rfl rfl
  whiskerRight_comp := by intro _ _ _ _ _ _ η; revert η; exact bool_all (fun _ _ => rfl) (fun _ _ => rfl)
  whisker_assoc := by intro _ _ _ _ _ _ _ η; revert η; exact bool_all (fun _ => rfl) (fun _ => rfl)
  whisker_exchange := by
    intro _ _ _ _ _ _ _ η θ; revert η θ; exact bool_all (bool_all rfl rfl) (bool_all rfl rfl)
  pentagon := by intros; rfl
  triangle := by intros; rfl

instance strict : Bicategory.Strict Pt where
  id_comp := by intros; rfl
  comp_id := by intros; rfl
  assoc := by intros; rfl
  leftUnitor_eqToIso := by intros; exact Iso.ext rfl
  rightUnitor_eqToIso := by intros; exact Iso.ext rfl
  associator_eqToIso := by intros; exact Iso.ext rfl

instance lim : HasLimits Pt :=
  ⟨fun _ _ => ⟨fun _ => HasLimit.mk
    ⟨⟨Pt.mk, ⟨fun _ => One.mk, fun _ _ _ => rfl⟩⟩,
     ⟨fun _ => One.mk, fun _ _ => rfl, fun _ _ _ => rfl⟩⟩⟩⟩

noncomputable instance cart : CartesianMonoidalCategory Pt :=
  CartesianMonoidalCategory.ofHasFiniteProducts

noncomputable instance clo : MonoidalClosed Pt where
  closed X :=
    { rightAdj := 𝟭 Pt
      adj := Adjunction.mkOfHomEquiv
        { homEquiv := fun _ _ =>
            ⟨fun _ => One.mk, fun _ => One.mk, fun _ => rfl, fun _ => rfl⟩
          homEquiv_naturality_left_symm := fun _ _ => rfl
          homEquiv_naturality_right := fun _ _ => rfl } }

end OMA.W294

theorem OMA.solution : type_of% @OMA.S_mo_203703.main := by
  intro H
  obtain ⟨cm, -⟩ := H OMA.W294.Pt
  let X : OMA.S_mo_203703.LaxArrow OMA.W294.Pt := ⟨OMA.W294.Pt.mk, OMA.W294.Pt.mk, OMA.W294.One.mk⟩
  let a : X ⟶ CategoryTheory.MonoidalCategoryStruct.tensorUnit (OMA.S_mo_203703.LaxArrow OMA.W294.Pt) :=
    (⟨OMA.W294.One.mk, OMA.W294.One.mk, false⟩ : OMA.S_mo_203703.LaxArrowHom _ _)
  let b : X ⟶ CategoryTheory.MonoidalCategoryStruct.tensorUnit (OMA.S_mo_203703.LaxArrow OMA.W294.Pt) :=
    (⟨OMA.W294.One.mk, OMA.W294.One.mk, true⟩ : OMA.S_mo_203703.LaxArrowHom _ _)
  have hab : a = b := CategoryTheory.CartesianMonoidalCategory.toUnit_unique a b
  have := congrArg OMA.S_mo_203703.LaxArrowHom.nat hab
  exact Bool.false_ne_true this
