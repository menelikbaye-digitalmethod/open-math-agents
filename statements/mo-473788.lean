import Mathlib

namespace OMA.S_mo_473788

open CategoryTheory CategoryTheory.Limits

universe u v₁ v₂ w₁ w₂

variable {I : Type v₁} {J : Type v₂} [Category.{w₁} I] [Category.{w₂} J]
variable {X : I ⥤ TopCat.{u}} {Y : J ⥤ TopCat.{u}}

def boxDiagram (X : I ⥤ TopCat.{u}) (Y : J ⥤ TopCat.{u}) : I × J ⥤ TopCat.{u} where
  obj s := TopCat.of (X.obj s.1 × Y.obj s.2)
  map f := TopCat.ofHom ((X.map f.1).hom.prodMap (Y.map f.2).hom)
  map_id s := by ext p <;> simp
  map_comp f g := by ext p <;> simp

def boxCocone (c : Cocone X) (d : Cocone Y) : Cocone (boxDiagram X Y) where
  pt := TopCat.of (c.pt × d.pt)
  ι := {
    app := fun s ↦ TopCat.ofHom ((c.ι.app s.1).hom.prodMap (d.ι.app s.2).hom)
    naturality := by
      intro s t f
      ext p
      exact Prod.ext (DFunLike.congr_fun (congrArg TopCat.Hom.hom (c.w f.1)) p.1)
        (DFunLike.congr_fun (congrArg TopCat.Hom.hom (d.w f.2)) p.2) }

def stageOpen (c : Cocone X) (U : Set c.pt) : Prop :=
  ∀ i, IsOpen ((c.ι.app i) ⁻¹' U)

def rectangleTest (c : Cocone X) (d : Cocone Y) : Prop :=
  ∀ W : Set (c.pt × d.pt),
    (∀ i j, IsOpen (Prod.map (c.ι.app i) (d.ι.app j) ⁻¹' W)) →
    ∀ x y, (x, y) ∈ W → ∃ U V, stageOpen c U ∧ stageOpen d V ∧
      x ∈ U ∧ y ∈ V ∧ U ×ˢ V ⊆ W

def hasSection (c : Cocone X) : Prop :=
  ∃ i, ∃ s : C(c.pt, X.obj i), Function.RightInverse s (c.ι.app i)

theorem main : ∀ [IsFiltered I] [IsFiltered J] (c : Cocone X) (d : Cocone Y),
    IsColimit c → IsColimit d →
    (Nonempty (IsColimit (boxCocone c d)) ↔ rectangleTest c d) ∧
    (hasSection c → hasSection d → Nonempty (IsColimit (boxCocone c d))) := by
  sorry

end OMA.S_mo_473788
