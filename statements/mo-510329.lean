import Mathlib

/-!
Title: About colimit-preserving approximation of functors from precubical sets to a cocomplete category
Source: https://mathoverflow.net/questions/510329

The coend in the question is the colimit indexed by the category of elements,
written here as the category of maps from representables into the presheaf.
A presheaf is exact for the approximation precisely when `F` preserves its
canonical density presentation. In particular every representable is exact.
-/
namespace OMA.S_mo_510329

open CategoryTheory CategoryTheory.Limits

universe u v w

variable {A : Type u} [Category.{u} A]
variable {C : Type v} [Category.{w} C] [HasColimitsOfSize.{u, u} C]

/-- The component of the coend comparison is invertible exactly when the
canonical colimit of representables presenting the presheaf is preserved. -/
theorem main :
    ∀ (F : (Aᵒᵖ ⥤ Type u) ⥤ C) (K : Aᵒᵖ ⥤ Type u),
      IsIso (colimit.desc _ (F.mapCocone (Presheaf.tautologicalCocone K))) ↔
        PreservesColimit (CostructuredArrow.proj yoneda K ⋙ yoneda) F := by
  sorry

end OMA.S_mo_510329
