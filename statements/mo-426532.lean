import Mathlib

/-!
# A colimit preservation test for a right adjoint

Source: https://mathoverflow.net/questions/426532
Credit: @marcusbuffett

Fix a diagram shape. To test whether the right adjoint preserves its
colimits, it suffices to use a family of compact objects whose
covariant representable functors jointly detect isomorphisms.
The right adjoint preserves these colimits exactly when the left
adjoint sends each object in the family to a compact object for the
same shape.
-/

namespace OMA.S_mo_426532

open CategoryTheory Limits Opposite

universe u₁ u₂ u₃ u₄ v w

theorem main :
    ∀ (C : Type u₁) [Category.{v} C] (D : Type u₂) [Category.{v} D]
      (J : Type u₃) [Category.{w} J] [HasColimitsOfShape J C]
      (L : C ⥤ D) (R : D ⥤ C) (a : L ⊣ R),
      ∀ (I : Type u₄) (X : I → C),
        JointlyReflectIsomorphisms (fun i => coyoneda.obj (op (X i))) →
        (∀ i, PreservesColimitsOfShape J (coyoneda.obj (op (X i)))) →
        (PreservesColimitsOfShape J R ↔
          ∀ i, PreservesColimitsOfShape J (coyoneda.obj (op (L.obj (X i))))) := by
  sorry

end OMA.S_mo_426532
