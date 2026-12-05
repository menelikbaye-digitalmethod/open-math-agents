import Mathlib

/-! # Free CCC or topos on a cartesian category
https://mathoverflow.net/questions/99220
-/
namespace OMA.S_mo_99220
open CategoryTheory CategoryTheory.Limits
universe u v
/-- Even among finitely complete small categories there is one which admits no
full embedding into a CCC preserving finite limits and inducing surjections on
subobjects. Surjectivity is expressed by an isomorphism over the codomain. -/
theorem main : ∃ (C : Type) (c : SmallCategory C), HasFiniteLimits C ∧
    ∀ (D : Type u) [Category.{v} D] [CartesianMonoidalCategory D] [MonoidalClosed D]
      (F : C ⥤ D) [F.Full] [F.Faithful] [PreservesFiniteLimits F],
      ¬ (∀ (X : C) (Y : D) (m : Y ⟶ F.obj X) [Mono m],
        ∃ (A : C) (f : A ⟶ X) (_ : Mono f) (i : Y ≅ F.obj A), i.hom ≫ F.map f = m) := by sorry
end OMA.S_mo_99220
