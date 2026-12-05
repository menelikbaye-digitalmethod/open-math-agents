import Mathlib
/-! # Preservation of Kan extensions
https://mathoverflow.net/questions/467760
-/
namespace OMA.S_mo_467760
open CategoryTheory Bicategory
universe w v u w' v' u'
def LeftUP {B : Type u} [Bicategory.{w,v} B] {a b c : B} (i : a ⟶ b) (f : a ⟶ c) (l : b ⟶ c) (η : f ⟶ i ≫ l) : Prop :=
  ∀ k : b ⟶ c, Function.Bijective (fun t : l ⟶ k => η ≫ (i ◁ t))
def RightUP {B : Type u} [Bicategory.{w,v} B] {a b c : B} (i : a ⟶ b) (f : a ⟶ c) (r : b ⟶ c) (eps : i ≫ r ⟶ f) : Prop :=
  ∀ k : b ⟶ c, Function.Bijective (fun t : k ⟶ r => (i ◁ t) ≫ eps)
theorem main : ∀ {B : Type u} {D : Type u'} [Bicategory.{w,v} B] [Bicategory.{w',v'} D]
    (F : Pseudofunctor B D) [∀ a b, (F.mapFunctor a b).Full] [∀ a b, (F.mapFunctor a b).Faithful]
    {a b c : B} (i : a ⟶ b) (f : a ⟶ c) (l : b ⟶ c),
    (∀ eta : f ⟶ i ≫ l, LeftUP (F.map i) (F.map f) (F.map l) (F.map₂ eta ≫ (F.mapComp i l).hom) → LeftUP i f l eta) ∧
    (∀ eps : i ≫ l ⟶ f, RightUP (F.map i) (F.map f) (F.map l) ((F.mapComp i l).inv ≫ F.map₂ eps) → RightUP i f l eps) := by sorry
end OMA.S_mo_467760
