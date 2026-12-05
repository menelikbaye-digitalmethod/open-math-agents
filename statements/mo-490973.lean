import Mathlib

/-
Title: The first term of two sided bar construction is an epimorphism?
Source: https://mathoverflow.net/questions/490973

The formal statement captures the categorical core: the degree-zero leg of
any colimit cocone on a simplicial object is an epimorphism.
-/
namespace OMA.S_mo_490973

open CategoryTheory CategoryTheory.Limits

 theorem main : ∀ {C : Type*} [Category C]
    (F : SimplexCategoryᵒᵖ ⥤ C) (c : Cocone F) (hc : IsColimit c),
    Epi (c.ι.app (Opposite.op (SimplexCategory.mk 0))) := by
  sorry

end OMA.S_mo_490973
