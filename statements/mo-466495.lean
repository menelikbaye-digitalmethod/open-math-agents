import Mathlib
/-! # Weighted limits and co-Yoneda
Source: https://mathoverflow.net/questions/466495
A weighted cone is a natural transformation from the weight to the co-Yoneda
hom diagram. Its universal property is equivalent to representing the weighted
cone presheaf, with the prescribed universal element.
-/
namespace OMA.S_mo_466495
open CategoryTheory Opposite
universe u
variable {C D : Type u} [Category.{u} C] [Category.{u} D]
def homDiagram (F : C ⥤ D) (X : D) : C ⥤ Type u := F ⋙ coyoneda.obj (op X)
def conePresheaf (W : C ⥤ Type u) (F : C ⥤ D) : Dᵒᵖ ⥤ Type u :=
  coyoneda ⋙ (Functor.whiskeringLeft C D (Type u)).obj F ⋙ coyoneda.obj (op W)
def universalMap (W : C ⥤ Type u) (F : C ⥤ D) (L : D)
    (π : W ⟶ homDiagram F L) : yoneda.obj L ⟶ conePresheaf W F :=
  yonedaEquiv.symm (show (conePresheaf W F).obj (op L) from π)
/-- The usual unique-factorization definition of a weighted limit is equivalent
 to representability of the weighted-cone presheaf, preserving its universal cone. -/
theorem main : ∀ {C D : Type u} [Category.{u} C] [Category.{u} D]
    (W : C ⥤ Type u) (F : C ⥤ D) (L : D)
    (π : W ⟶ homDiagram F L),
    (∀ (X : D) (α : W ⟶ homDiagram F X),
      ∃! f : X ⟶ L, ∀ (c : C) (w : W.obj c), f ≫ π.app c w = α.app c w) ↔
    ∃ e : yoneda.obj L ≅ conePresheaf W F, e.hom = universalMap W F L π := by sorry
end OMA.S_mo_466495
