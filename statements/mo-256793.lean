import Mathlib
/-! # Colimits of algebras of an endofunctor
https://mathoverflow.net/questions/256793

Reduction to the cited Corollaries 2.75 (accessibility) and 2.47
(cocompleteness of complete accessible categories). -/
namespace OMA.S_mo_256793
open CategoryTheory CategoryTheory.Limits
universe u v
theorem main : ∀ (C : Type u) [Category.{v} C] (κ : Cardinal.{v}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable C κ] [HasLimitsOfSize.{v,v} C]
    (T : C ⥤ C) [T.IsCardinalAccessible κ]
    [IsAccessibleCategory.{v} (Endofunctor.Algebra T)],
    (∀ (D : Type (max u v)) [Category.{v} D] [IsAccessibleCategory.{v} D]
      [HasLimitsOfSize.{v,v} D], HasColimitsOfSize.{v,v} D) →
    HasColimitsOfSize.{v,v} (Endofunctor.Algebra T) := by sorry
end OMA.S_mo_256793
