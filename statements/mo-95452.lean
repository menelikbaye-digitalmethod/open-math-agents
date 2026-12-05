import Mathlib
/-! # Uniqueness of f-localization
https://mathoverflow.net/questions/95452

We work in the homotopy category (so weak equivalences become isomorphisms), in the case explicitly allowed in the question where F is itself a localization. The mapping-out bijections express its universal property and the mapping-out criterion for an f-equivalence. -/
namespace OMA.S_mo_95452
open CategoryTheory
universe v u
theorem main : ∀ {C : Type u} [Category.{v} C] (localF : C → Prop) (L F : C ⥤ C)
    (i : 𝟭 C ⟶ L) (j : 𝟭 C ⟶ F)
    (hL : ∀ X Z, localF Z → Function.Bijective (fun k : L.obj X ⟶ Z => i.app X ≫ k))
    (lL : ∀ X, localF (L.obj X)) (lF : ∀ X, localF (F.obj X))
    (hF : ∀ X T, Function.Bijective (fun k : F.obj X ⟶ F.obj T => j.app X ≫ k)) ,
    (∃! t : L ⟶ F, ∀ X, i.app X ≫ t.app X = j.app X) ∧
    (∀ X, i.app X ≫ L.map (j.app X) = j.app X ≫ i.app (F.obj X)) ∧
    (∀ X, IsIso (i.app (F.obj X))) ∧
    (∀ {X Y} (a : X ⟶ Y), (∀ Z, localF Z → Function.Bijective (fun k : Y ⟶ Z => a ≫ k)) → IsIso (L.map (F.map a))) := by sorry
end OMA.S_mo_95452
