import Mathlib
/-! # Étale sites for stacks
https://mathoverflow.net/questions/364072

The naive interpretation of “sheaves on the Čech nerve” as *all* diagrams of
sheaves on its levels is already wrong for the identity atlas.  In the
identity-atlas case the Čech nerve is constant, so this interpretation gives
the functor category `SimplexCategory ⥤ A`, while pullback from the stack gives
the constant-diagram functor.  The latter is not essentially surjective as
soon as the sheaf category `A` has a sheaf with two distinct sections.
Thus one must impose cartesian/descent compatibility; it is that compatible
subcategory, not the unrestricted diagram category, that compares with
sheaves on the stack.
-/
namespace OMA.S_mo_364072
open CategoryTheory
universe u
theorem main : ∀ {C : Type u} [Category.{u} C] (J : GrothendieckTopology C)
    (A : Sheaf J AddCommGrpCat.{u}) (T : C) (x y : A.obj.obj (Opposite.op T)), x ≠ y →
    ¬ (Functor.const SimplexCategory : Sheaf J AddCommGrpCat.{u} ⥤ (SimplexCategory ⥤ Sheaf J AddCommGrpCat.{u})).EssSurj := by sorry
end OMA.S_mo_364072
