import Mathlib

/-! What is a homotopy between bisimplicial maps?
https://mathoverflow.net/questions/155817
-/
namespace OMA.S_mo_155817
open CategoryTheory
abbrev D := SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ
abbrev Bi := D ⥤ Type
abbrev sq : D := (Opposite.op (SimplexCategory.mk 1), Opposite.op (SimplexCategory.mk 1))
/-- The external-square cylinder, using the representable at bidegree (1,1). -/
def cyl (A : Bi) : Bi where
  obj X := A.obj X × (sq ⟶ X)
  map f := ↾fun x => (A.map f x.1, x.2 ≫ f)
  map_id X := by
    apply ConcreteCategory.hom_ext _ _
    intro x
    simp
  map_comp f g := by
    apply ConcreteCategory.hom_ext _ _
    intro x
    simp [Category.assoc]
    exact A.map_comp_apply f g x.1

def vertex (i : Fin 2) (X : D) : sq ⟶ X :=
  ((SimplexCategory.const X.1.unop (.mk 1) i).op,
    (SimplexCategory.const X.2.unop (.mk 1) i).op)

theorem main : ∀ (A B : Bi) (F G : A ⟶ B)
    (H : ∀ X : D, A.obj X → (sq ⟶ X) → B.obj X),
    (∃ T : cyl A ⟶ B, (∀ X a t, T.app X (a,t) = H X a t) ∧
      (∀ X a, T.app X (a, vertex 0 X) = F.app X a) ∧
      (∀ X a, T.app X (a, vertex 1 X) = G.app X a)) ↔
    (∀ p p' q (f : p ⟶ p') (a : A.obj (p,q)) (t : sq ⟶ (p,q)),
      H (p',q) (A.map (f,𝟙 q) a) (t ≫ (f,𝟙 q)) = B.map (f,𝟙 q) (H (p,q) a t)) ∧
    (∀ p q q' (g : q ⟶ q') (a : A.obj (p,q)) (t : sq ⟶ (p,q)),
      H (p,q') (A.map (𝟙 p,g) a) (t ≫ (𝟙 p,g)) = B.map (𝟙 p,g) (H (p,q) a t)) ∧
    (∀ X a, H X a (vertex 0 X) = F.app X a) ∧
    (∀ X a, H X a (vertex 1 X) = G.app X a) := by sorry
end OMA.S_mo_155817
