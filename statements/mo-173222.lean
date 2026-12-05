import Mathlib

/-! # When do localizations of presentable (infinity) categories commute?
Source: https://mathoverflow.net/questions/173222

An ordinary-category answer: if the ambient R-localization endofunctor is a
right adjoint, test its left adjoint on the original S-arrows, without first
saturating either class. No containment between the classes is required.
-/
namespace OMA.S_mo_173222
open CategoryTheory
universe v u
variable {C : Type u} [Category.{v} C]
def Local (S : MorphismProperty C) (X : C) : Prop :=
  ∀ ⦃A B : C⦄ (s : A ⟶ B), S s →
    Function.Bijective (fun g : B ⟶ X => s ≫ g)

theorem main : ∀ (R S : MorphismProperty C) (L F : C ⥤ C) (η : 𝟭 C ⟶ L),
    (∀ X, Local R (L.obj X)) →
    (∀ X Y, Local R Y →
      Function.Bijective (fun g : L.obj X ⟶ Y => η.app X ≫ g)) →
    (F ⊣ L) →
    ((∀ X, Local S X → Local S (L.obj X)) ↔
      (∀ ⦃A B : C⦄ (s : A ⟶ B), S s → ∀ X, Local S X →
        Function.Bijective (fun g : F.obj B ⟶ X => F.map s ≫ g))) := by sorry
end OMA.S_mo_173222
