import Mathlib
/-! # Universal morphisms for a two-variable adjunction
Source: https://mathoverflow.net/questions/124827

The two coherence equations for a family of universal arrows express
naturality in the target and dinaturality in the parameter. The hom-set side
includes naturality in all three variables. Applying this criterion to each
variable gives the universal-morphism formulation of a two-variable adjunction.
-/
open CategoryTheory Opposite
universe u v
namespace OMA.S_mo_124827
variable {A B C : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C]
def Universal (F : A ⥤ B ⥤ C) (R : Aᵒᵖ ⥤ C ⥤ B) : Prop :=
  ∃ e : ∀ a c, (F.obj a).obj ((R.obj (op a)).obj c) ⟶ c,
    (∀ a c b (h : (F.obj a).obj b ⟶ c), ∃! k : b ⟶ (R.obj (op a)).obj c,
      (F.obj a).map k ≫ e a c = h) ∧
    (∀ a c c' (g : c ⟶ c'), (F.obj a).map ((R.obj (op a)).map g) ≫ e a c' = e a c ≫ g) ∧
    (∀ a a' (f : a ⟶ a') c, (F.map f).app ((R.obj (op a')).obj c) ≫ e a' c =
      (F.obj a).map ((R.map f.op).app c) ≫ e a c)
def HomAdjunction (F : A ⥤ B ⥤ C) (R : Aᵒᵖ ⥤ C ⥤ B) : Prop :=
  ∃ E : ∀ a b c, ((F.obj a).obj b ⟶ c) ≃ (b ⟶ (R.obj (op a)).obj c),
    (∀ a b b' c (k : b' ⟶ b) (h : (F.obj a).obj b ⟶ c),
      E a b' c ((F.obj a).map k ≫ h) = k ≫ E a b c h) ∧
    (∀ a b c c' (g : c ⟶ c') (h : (F.obj a).obj b ⟶ c),
      E a b c' (h ≫ g) = E a b c h ≫ (R.obj (op a)).map g) ∧
    (∀ a a' (f : a ⟶ a') b c (h : (F.obj a').obj b ⟶ c),
      E a b c ((F.map f).app b ≫ h) = E a' b c h ≫ (R.map f.op).app c)
theorem main : ∀ (F : A ⥤ B ⥤ C) (R : Aᵒᵖ ⥤ C ⥤ B),
    Universal F R ↔ HomAdjunction F R := by sorry
end OMA.S_mo_124827
