import Mathlib

/-! Source: https://mathoverflow.net/questions/504339 -/

namespace OMA.S_mo_504339

open CategoryTheory CategoryTheory.Functor

universe u v

/-- The nerve of the Yoneda embedding is naturally isomorphic to the identity on presheaves, after lifting the values to the universe of natural transformations. -/
theorem main : ∀ (C : Type u) [Category.{v} C],
    Nonempty (((whiskeringRight Cᵒᵖ (Type v) (Type (max u v))).obj uliftFunctor.{u}) ≅
      (yoneda (C := Cᵒᵖ ⥤ Type v) ⋙
        (whiskeringLeft Cᵒᵖ (Cᵒᵖ ⥤ Type v)ᵒᵖ (Type (max u v))).obj
          (yoneda (C := C)).op)) := by sorry

end OMA.S_mo_504339
