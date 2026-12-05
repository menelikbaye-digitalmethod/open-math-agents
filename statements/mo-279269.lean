import Mathlib

/-! Does the totality of $E_n$-operads in a given category has any interesting structure?
https://mathoverflow.net/questions/279269

Use the category `C` of operads in the given ambient category, its weak equivalences
`W`, the localization `L` to the homotopy category, and the chosen little n-disks
model `E`. The construction works for any such relative category. Objects are
actual models, not markings: membership is the existence of a zigzag of weak
equivalences. Arrows are isomorphisms in the homotopy category. This ordinary
moduli groupoid is presented by the homotopy automorphisms of one model. -/

namespace OMA.S_mo_279269
open CategoryTheory
universe v u w t
variable {C : Type u} [Category.{v} C] {D : Type t} [Category.{w} D]

def Models (W : MorphismProperty C) (E : C) :=
  {X : C // Relation.EqvGen (fun A B : C => ∃ f : A ⟶ B, W f) E X}

structure OperadModels (L : C ⥤ D) (W : MorphismProperty C) (E : C) where
  model : Models W E

instance (L : C ⥤ D) (W : MorphismProperty C) (E : C) : Groupoid (OperadModels L W E) where
  Hom X Y := L.obj X.model.val ≅ L.obj Y.model.val
  id X := Iso.refl _
  comp f g := f.trans g
  inv f := f.symm
  id_comp f := Iso.ext (by exact Category.id_comp _)
  comp_id f := Iso.ext (by exact Category.comp_id _)
  assoc f g h := Iso.ext (by exact Category.assoc _ _ _)
  inv_comp f := Iso.ext f.inv_hom_id
  comp_inv f := Iso.ext f.hom_inv_id

def BaseModel (_A : D) := Unit

instance (A : D) : Groupoid (BaseModel A) where
  Hom _ _ := A ≅ A
  id _ := Iso.refl A
  comp f g := f.trans g
  inv f := f.symm
  id_comp f := Iso.ext (by exact Category.id_comp _)
  comp_id f := Iso.ext (by exact Category.comp_id _)
  assoc f g h := Iso.ext (by exact Category.assoc _ _ _)
  inv_comp f := Iso.ext f.inv_hom_id
  comp_inv f := Iso.ext f.hom_inv_id

def includeModel (L : C ⥤ D) (W : MorphismProperty C) (E : C) : BaseModel (L.obj E) ⥤ OperadModels L W E where
  obj _ := ⟨⟨E, Relation.EqvGen.refl E⟩⟩
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

theorem main : ∀ (W : MorphismProperty C) (L : C ⥤ D) [L.IsLocalization W] (E : C), (includeModel L W E).IsEquivalence := by sorry
end OMA.S_mo_279269
