import Mathlib

/-!
# Internal sets in a category
Source: https://mathoverflow.net/questions/282119
Credit: @Aryan-Poonacha
Models are finite-limit-preserving functors on the opposite of finite sets, with natural transformations as morphisms.
Recovery means equivalence of categories.
-/

namespace OMA.S_mo_282119

open CategoryTheory CategoryTheory.Limits

universe u v

theorem main : ∀ (C : Type u) [Category.{v} C] [HasFiniteLimits C],
    Nonempty (ObjectProperty.FullSubcategory
      (fun F : FintypeCat.{0}ᵒᵖ ⥤ C => PreservesFiniteLimits F) ≌ C) := by
  sorry

end OMA.S_mo_282119
