import Mathlib
/-! # Category of separated presheaves (over any site)
https://mathoverflow.net/questions/332787 -/
namespace OMA.S_mo_332787
open CategoryTheory
universe u
structure Obj where
  B : Cat.{u,u}
  J : GrothendieckTopology B
  P : Bᵒᵖ ⥤ Type u
structure Hom (X Y : Obj.{u}) where
  f : X.B ⥤ Y.B
  a : X.P ⟶ f.op ⋙ Y.P
instance : Category Obj.{u} where
  Hom := Hom
  id X := ⟨𝟭 _, 𝟙 X.P⟩
  comp p q := ⟨p.f ⋙ q.f, p.a ≫ Functor.whiskerLeft p.f.op q.a⟩
  id_comp := by rintro X Y ⟨f,a⟩; rfl
  comp_id := by rintro X Y ⟨f,a⟩; rfl
  assoc := by rintro X Y Z W ⟨f,a⟩ ⟨g,b⟩ ⟨h,c⟩; rfl
def sep : ObjectProperty Obj.{u} := fun X => ∀ (U : X.B) (S : Sieve U), S ∈ X.J U → ∀ x y : X.P.obj (.op U), (∀ (V : X.B) (i : V ⟶ U), S i → X.P.map i.op x = X.P.map i.op y) → x = y
theorem main : Nonempty (Reflective sep.{u}.ι) := by sorry
end OMA.S_mo_332787
