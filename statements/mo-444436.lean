import Mathlib
/-! # Exactness of restriction to the small étale site
https://mathoverflow.net/questions/444436 -/
namespace OMA.S_mo_444436
open CategoryTheory Opposite
/-- In the big site over X, E is the class of étale maps and points is the underlying point functor. Covers are jointly surjective étale families. -/
def LocalExact {M : Type} [SmallCategory M] (points : M ⥤ Type) (E : MorphismProperty M) {X : M}
    {A B D : (Over X)ᵒᵖ ⥤ AddCommGrpCat.{0}} (f : A ⟶ B) (g : B ⟶ D) : Prop :=
  f ≫ g = 0 ∧ ∀ (U : Over X) (b : B.obj (op U)), g.app (op U) b = 0 →
    ∀ x : points.obj U.left, ∃ (V : Over X) (h : V ⟶ U), E h.left ∧
      x ∈ Set.range (points.map h.left) ∧ ∃ a : A.obj (op V), f.app (op V) a = B.map h.op b
/-- Objects of the small étale site over X. -/
abbrev SmallSite {M : Type} [SmallCategory M] (E : MorphismProperty M) (X : M) :=
  ObjectProperty.FullSubcategory (fun U : Over X => E U.hom)
/-- Local exactness on the big étale site implies local exactness after restriction to the small étale site. Stated for section functors, hence also for sheaves. -/
theorem main : ∀ {M : Type} [SmallCategory M] (points : M ⥤ Type) (E : MorphismProperty M)
    [E.IsStableUnderComposition] (X : M) {A B D : (Over X)ᵒᵖ ⥤ AddCommGrpCat.{0}}
    (f : A ⟶ B) (g : B ⟶ D), LocalExact points E f g →
    (∀ (U : SmallSite E X) (a : A.obj (op U.obj)), g.app _ (f.app _ a) = 0) ∧
    ∀ (U : SmallSite E X) (b : B.obj (op U.obj)), g.app _ b = 0 →
    ∀ x : points.obj U.obj.left, ∃ (V : SmallSite E X) (h : V ⟶ U), E h.hom.left ∧
      x ∈ Set.range (points.map h.hom.left) ∧ ∃ a : A.obj (op V.obj),
        f.app _ a = B.map h.hom.op b := by sorry
end OMA.S_mo_444436
