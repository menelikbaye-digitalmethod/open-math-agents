import Mathlib
/-! # On locally-reflective subcategories
https://mathoverflow.net/questions/67389

A negative conclusion about restriction: even for small categories, the slice
hypotheses need not give either fullness or faithfulness on presheaves.
-/
namespace OMA.S_mo_67389
open CategoryTheory
abbrev restrict {C D : Type} [SmallCategory C] [SmallCategory D] (i : C ⥤ D) :=
  (Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (Type)).obj i.op

theorem main : ∃ (C D : Type) (_ : SmallCategory C) (_ : SmallCategory D) (i : C ⥤ D),
    (∀ c, (Over.post (X := c) i).Full ∧ (Over.post (X := c) i).Faithful ∧
      (Over.post (X := c) i).IsRightAdjoint) ∧ ¬ (restrict i).Full ∧ ¬ (restrict i).Faithful := by sorry
end OMA.S_mo_67389
