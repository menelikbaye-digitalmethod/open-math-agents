import Mathlib

/-! # When are the categories of algebras over props (co)complete?
https://mathoverflow.net/questions/221403

Take the free one-colored rational linear PROP on one operation () → ().
By its presentation an algebra in rational vector spaces consists of the space
assigned to the color and an endomorphism of the tensor unit ℚ. On both empty
tensor powers an algebra morphism induces the identity, hence it must preserve
this endomorphism literally. The resulting category fails even to have an
initial object, as required for local presentability.
-/
namespace OMA.S_mo_221403
open CategoryTheory

structure Alg where
  space : ModuleCat.{0} ℚ
  op : ℚ →ₗ[ℚ] ℚ

def Hom (A B : Alg) := {_f : A.space ⟶ B.space // A.op = B.op}

instance : CategoryTheory.Category Alg where
  Hom := Hom
  id A := ⟨𝟙 A.space, rfl⟩
  comp f g := ⟨f.val ≫ g.val, f.property.trans g.property⟩
  id_comp := by intros; apply Subtype.ext; simp
  comp_id := by intros; apply Subtype.ext; simp
  assoc := by intros; apply Subtype.ext; simp

theorem main : ¬ CategoryTheory.Limits.HasInitial Alg := by sorry
end OMA.S_mo_221403
