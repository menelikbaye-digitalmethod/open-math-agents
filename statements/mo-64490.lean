import Mathlib
/-! # When is the subobject classifier of a functor category a cogenerator?
Source: https://mathoverflow.net/questions/64490

The question asks whether the subobject classifier always separates distinct
parallel morphisms in a presheaf category. -/
open CategoryTheory
namespace OMA.S_mo_64490
/-- The presheaf of sieves, i.e. the subobject classifier. -/
def omega (C : Type) [SmallCategory C] : Cᵒᵖ ⥤ Type where
  obj X := Sieve X.unop
  map f := TypeCat.ofHom (fun S => S.pullback f.unop)
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro S
    exact Sieve.pullback_id
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro S
    exact Sieve.pullback_comp S

theorem main : ∀ (C : Type) [SmallCategory C],
    ∀ (X Y : Cᵒᵖ ⥤ Type) (α β : X ⟶ Y), α ≠ β →
      ∃ s : Y ⟶ omega C, α ≫ s ≠ β ≫ s := by sorry
end OMA.S_mo_64490
