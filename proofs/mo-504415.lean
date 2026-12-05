import OMAStatements.S_mo_504415
import Mathlib

open CategoryTheory
open OMA.S_mo_504415


universe u v
abbrev Obj : Type u := ULift.{u} Bool

instance : Category.{v} (Obj.{u}) where
  Hom _ _ := ULift.{v} ℕ
  id _ := ⟨1⟩
  comp f g := ⟨f.down * g.down⟩
  id_comp := by intros; apply ULift.ext; simp
  comp_id := by intros; apply ULift.ext; simp
  assoc := by intros; apply ULift.ext; simp [Nat.mul_assoc]

noncomputable def bad : DerivedGeomMorphism (Obj.{u}) (Obj.{u}) where
  iStar := 𝟭 _
  iLower := 𝟭 _
  adj := Adjunction.id
  tensorX := CategoryTheory.Prod.snd _ _
  tensorY := CategoryTheory.Prod.snd _ _
  RHomX := CategoryTheory.Prod.snd _ _
  RHomY := CategoryTheory.Prod.snd _ _
  tensorHomAdjX := fun _ => Adjunction.id
  tensorHomAdjY := fun _ => Adjunction.id
  iStarTensor := Iso.refl _
  projFormula := Iso.refl _
  can1 := { app := fun _ => ⟨0⟩, naturality := by intro X Y f; change ULift.up (f.2.down * 0) = ULift.up (0 * f.2.down); apply ULift.ext; simp }
  can2 := { app := fun _ => ⟨0⟩, naturality := by intro X Y f; change ULift.up (f.2.down * 0) = ULift.up (0 * f.2.down); apply ULift.ext; simp }


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504415.main) := by
  intro h
  let z : Obj := ⟨false⟩
  have hi := (h Obj Obj bad z z).1
  let _ : IsIso (bad.can1App z z) := hi
  have he := IsIso.hom_inv_id (bad.can1App z z)
  have he' := congrArg ULift.down he
  change 0 * _ = 1 at he'
  omega
