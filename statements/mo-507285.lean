import Mathlib

/-! Source: https://mathoverflow.net/questions/507285 -/

namespace OMA.S_mo_507285

open CategoryTheory Opposite

/-- The additive Yoneda embedding sends a small additive category into
abelian-group-valued additive presheaves. The representing objects lift
against pointwise surjections, so these presheaves are projective. -/
theorem main : ∀ (C : Type) [SmallCategory C] [Preadditive C],
    ∃ E : C ⥤ Cᵒᵖ ⥤ AddCommGrpCat.{0},
      E.Full ∧ E.Faithful ∧ (∀ X, (E.obj X).Additive) ∧
      ∀ X (F G : Cᵒᵖ ⥤ AddCommGrpCat.{0}) [F.Additive] [G.Additive]
        (e : F ⟶ G), (∀ Y, Function.Surjective (e.app Y)) →
        ∀ h : E.obj X ⟶ G, ∃ g : E.obj X ⟶ F, g ≫ e = h := by sorry

end OMA.S_mo_507285
