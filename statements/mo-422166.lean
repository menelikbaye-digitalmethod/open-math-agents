import Mathlib
/-! # Constructing new categories by adding structure
Source: https://mathoverflow.net/questions/422166

A sufficient transport setting: raw identity and composition operations whose
images obey the functor equations can be given category laws by an injective
map on each hom set. On the resulting category, raw monoidal data and coherent
comparison maps to a monoidal category suffice to induce all monoidal laws.
-/
namespace OMA.S_mo_422166
open CategoryTheory
universe u v u' v'
theorem main :
    (∀ (C : Type u) [Category.{v} C] (D : Type u') [CategoryStruct.{v'} D]
      (obj : D → C)
      (map : ∀ {X Y : D}, (X ⟶ Y) → (obj X ⟶ obj Y)),
      (∀ X Y, Function.Injective (@map X Y)) →
      (∀ X, map (𝟙 X) = 𝟙 (obj X)) →
      (∀ {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z), map (f ≫ g) = map f ≫ map g) →
      Nonempty (Category.{v'} D)) ∧
    (∀ (C : Type u) [Category.{v} C] [MonoidalCategory C]
      (D : Type u') [Category.{v'} D] [MonoidalCategoryStruct D]
      (F : D ⥤ C) [F.Faithful],
      Monoidal.InducingFunctorData F → Nonempty (MonoidalCategory D)) := by sorry
end OMA.S_mo_422166
