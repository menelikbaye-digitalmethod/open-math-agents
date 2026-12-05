import Mathlib

/-! # Fat Delta category and fat simplex
https://mathoverflow.net/questions/495763
-/
namespace OMA.S_mo_495763
open CategoryTheory
abbrev D := WideSubcategory (MorphismProperty.epimorphisms SimplexCategory)
abbrev Fat := WideSubcategory (MorphismProperty.monomorphisms (Arrow D))
abbrev U := wideSubcategoryInclusion (MorphismProperty.epimorphisms SimplexCategory)
abbrev simplex (n : SimplexCategory) := nerve (Over n)
/-- Edges in the fat simplex at the target, starting at the pushed-forward
source vertex and ending at the target vertex. We use the arrow presentation
of a nerve 1-simplex with specified endpoints. -/
abbrev Edges (X Y : Fat) (b : X.obj.right ⟶ Y.obj.right) :=
  {e : Over.mk (U.map X.obj.hom ≫ U.map b) ⟶ Over.mk (U.map Y.obj.hom) //
    ∃ a : X.obj.left ⟶ Y.obj.left, U.map a = e.left ∧ Mono a}
/-- Recover the homs over a given base map from edges of the fat simplex:
monicity need only be tested on the domain leg, in the epi category. -/
theorem main : ∀ (X Y : Fat) (b : X.obj.right ⟶ Y.obj.right),
  ∃ E : {f : X ⟶ Y // f.hom.right = b} ≃ Edges X Y b,
    ∀ f, (E f).val.left = U.map f.val.hom.left := by sorry
end OMA.S_mo_495763
