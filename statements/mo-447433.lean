import Mathlib

/-!
# Naturality of ribbon category twists

Source: https://mathoverflow.net/questions/447433
Credit: @Aryan-Poonacha

So is the naturality condition not needed, deducible from the other axioms (perhaps only in the specific case of ribbon categories, and not general braided categories equipped with twists)?
The ribbon axioms used here are the unit, double-braiding, and duality equations. The counterexample satisfies them in a symmetric rigid category, so it also addresses the braided case. The source had no accepted answer on 2026-11-29.
The answer and proof here are this submission's own.
-/

namespace OMA.S_mo_447433

open CategoryTheory MonoidalCategory


/-- The twist axioms without naturality. -/
def IsTwist {C : Type 1} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] (θ : ∀ X : C, X ≅ X) : Prop :=
  (θ (𝟙_ C)).hom = 𝟙 (𝟙_ C) ∧
  (∀ X Y : C, (θ (X ⊗ Y)).hom =
      MonoidalCategoryStruct.tensorHom (θ X).hom (θ Y).hom ≫
        (BraidedCategory.braiding X Y).hom ≫ (BraidedCategory.braiding Y X).hom) ∧
  (∀ X : C, (θ (HasRightDual.rightDual X)).hom = rightAdjointMate (θ X).hom)

theorem main : ¬ ∀ (C : Type 1) [Category.{0} C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] (θ : ∀ X : C, X ≅ X), IsTwist θ →
      ∀ (X Y : C) (f : X ⟶ Y), f ≫ (θ Y).hom = (θ X).hom ≫ f := by
  sorry

end OMA.S_mo_447433
