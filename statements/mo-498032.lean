import Mathlib

/-!
The question asks for a restricted form of the Yoneda lemma. This file states the Yoneda lemma
itself: for an object X of a category C and a presheaf F on C, natural transformations from the
represented presheaf yoneda X to F correspond bijectively to elements of F(X).

Source: https://mathoverflow.net/questions/498032
-/

namespace OMA.S_mo_498032

open CategoryTheory

/-- The Yoneda lemma: (yoneda X ⟶ F) ≃ F(X). -/
theorem main : ∀ (C : Type) [Category.{0} C] (X : C) (F : Cᵒᵖ ⥤ Type),
    Nonempty ((yoneda.obj X ⟶ F) ≃ F.obj (Opposite.op X)) := by
  sorry

end OMA.S_mo_498032
