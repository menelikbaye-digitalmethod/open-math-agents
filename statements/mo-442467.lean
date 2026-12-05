import Mathlib

/-!
# Which Ends preserve filtered colimits?

Source: https://mathoverflow.net/questions/442467

The question asks whether there exist categories `C` not equivalent to a finitely generated
category for which the end functor `∫_{x ∈ C} : (Cᵒᵖ ⥤ C ⥤ Type) ⥤ Type` nevertheless
preserves all filtered colimits.

The answer is yes. Here we formalize the existence of a small category `C` such that:
1. `C` is not equivalent to any category `D` with finitely many objects (in particular, `C` is
   not equivalent to any finitely generated category).
2. For every small filtered category `I`, the end functor
   `endFunctor C Type : (Cᵒᵖ ⥤ C ⥤ Type) ⥤ Type` preserves colimits of shape `I` (so the
   canonical comparison morphism `colim_{i ∈ I} ∫_C A_i ⟶ ∫_C colim_{i ∈ I} A_i` is an
   isomorphism for every filtered diagram `A : I ⥤ (Cᵒᵖ ⥤ C ⥤ Type)`).
-/

namespace OMA.S_mo_442467

open CategoryTheory CategoryTheory.Limits

theorem main :
    ∃ (C : Type) (_ : SmallCategory C),
      (¬ ∃ (D : Type) (_ : SmallCategory D) (_ : Finite D), Nonempty (C ≌ D)) ∧
      ∀ (I : Type) [SmallCategory I] [IsFiltered I],
        PreservesColimitsOfShape I (endFunctor C Type) := by
  sorry

end OMA.S_mo_442467
