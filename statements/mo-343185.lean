import Mathlib

/-! # Adjunctions in a weak 2-category
https://mathoverflow.net/questions/343185

For prescribed unit and counit, the two triangle pastings are identities exactly when these data give a bicategorical adjunction. -/
namespace OMA.S_mo_343185
open CategoryTheory CategoryTheory.Bicategory
open scoped Bicategory
universe w v u
theorem main : ∀ {B : Type u} [Bicategory.{w,v} B] {X Y : B} (f : X ⟶ Y) (g : Y ⟶ X)
    (eta : 𝟙 X ⟶ f ≫ g) (eps : g ≫ f ⟶ 𝟙 Y),
    (∃ A : Bicategory.Adjunction f g, A.unit = eta ∧ A.counit = eps) ↔
    ((λ_ f).inv ≫ (eta ▷ f) ≫ (α_ f g f).hom ≫ (f ◁ eps) ≫ (ρ_ f).hom = 𝟙 f) ∧
    ((ρ_ g).inv ≫ (g ◁ eta) ≫ (α_ g f g).inv ≫ (eps ▷ g) ≫ (λ_ g).hom = 𝟙 g) := by sorry
end OMA.S_mo_343185
