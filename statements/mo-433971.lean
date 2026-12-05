import Mathlib

/-! # A presentable-object test for preservation of small limits
https://mathoverflow.net/questions/433971 -/
namespace OMA.S_mo_433971
open CategoryTheory CategoryTheory.Limits
universe u v w
theorem main : ∀ (C : Type u) (D : Type v) [Category.{w} C] [Category.{w} D]
    [IsLocallyPresentable.{w} C] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable D κ] [HasLimitsOfSize.{w,w} C] [HasLimitsOfSize.{w,w} D]
    (F : C ⥤ D), PreservesLimitsOfSize.{w,w} F ↔
      ∀ (J : Type w) [SmallCategory J] (K : J ⥤ C)
        (A : D), IsCardinalPresentable A κ → Function.Bijective (fun f : A ⟶ F.obj (limit K) => f ≫ limit.post K F) := by sorry
end OMA.S_mo_433971
