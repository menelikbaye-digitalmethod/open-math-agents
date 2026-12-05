import Mathlib
/-! # A universal cylinder test for fullness of precomposition
https://mathoverflow.net/questions/468121 -/
namespace OMA.S_mo_468121
open CategoryTheory
universe u
variable {C D : Type u} [Category.{u} C] [Category.{u} D] (F : C ⥤ D)
structure Vertex (F : C ⥤ D) where
  level : Bool
  point : D
inductive Edge : Vertex F → Vertex F → Type u
  | side (i : Bool) {x y : D} (f : x ⟶ y) : Edge ⟨i,x⟩ ⟨i,y⟩
  | bridge (a : C) : Edge ⟨false,F.obj a⟩ ⟨true,F.obj a⟩
instance : Quiver (Vertex F) := ⟨Edge F⟩
abbrev V (i : Bool) (x : D) : Paths (Vertex F) := ⟨i,x⟩
def side (i : Bool) {x y : D} (f : x ⟶ y) : V F i x ⟶ V F i y := (Paths.of (Vertex F)).map (Edge.side i f)
def bridge (a : C) : V F false (F.obj a) ⟶ V F true (F.obj a) := (Paths.of (Vertex F)).map (Edge.bridge a)
inductive Rel : HomRel (Paths (Vertex F))
  | ident (i : Bool) (x : D) : Rel (side F i (𝟙 x)) (𝟙 _)
  | comp (i : Bool) {x y z : D} (f : x ⟶ y) (g : y ⟶ z) : Rel (side F i (f ≫ g)) (side F i f ≫ side F i g)
  | square {a b : C} (f : a ⟶ b) : Rel (side F false (F.map f) ≫ bridge F b) (bridge F a ≫ side F true (F.map f))
abbrev cylinder := CategoryTheory.Quotient (Rel F)
abbrev π := CategoryTheory.Quotient.functor (Rel F)
def face (i : Bool) : D ⥤ cylinder F where
  obj x := (π F).obj (V F i x)
  map f := (π F).map (side F i f)
  map_id x := by simpa using CategoryTheory.Quotient.sound _ (Rel.ident (F := F) i x)
  map_comp f g := by simpa using CategoryTheory.Quotient.sound _ (Rel.comp (F := F) i f g)
theorem main : ∀ {C D : Type u} [Category.{u} C] [Category.{u} D] (F : C ⥤ D),
    (∀ (X : Type u) [Category.{u} X], ((Functor.whiskeringLeft C D X).obj F).Full) ↔
    ∃ t : face F false ⟶ face F true, ∀ a : C, t.app (F.obj a) = (π F).map (bridge F a) := by sorry
end OMA.S_mo_468121
