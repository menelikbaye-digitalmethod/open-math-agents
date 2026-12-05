import Mathlib

/-!
# The category of product projections in an abelian category

Source: https://mathoverflow.net/questions/438153
Credit: @harryxo

Claudio Pisani considers the wide subcategory formed by maps that are legs of
product cones and asks for interesting instances.

Formalization notes:
* A product projection is a leg of a limiting fan over a small discrete family,
  with isomorphisms identifying the source with the product and the target with
  the selected factor.
* In every abelian category these maps are exactly the split epimorphisms.
  This identifies the projection subcategory in particular for abelian groups
  and for modules over a ring.
-/

namespace OMA.S_mo_438153

open CategoryTheory CategoryTheory.Limits

/-- A leg of a limit cone over a discrete diagram, up to isomorphisms of endpoints. -/
def ProductProjection {C : Type*} [Category* C] {X Y : C} (f : X ⟶ Y) : Prop :=
  ∃ (I : Type) (objects : I → C) (i : I) (c : Fan objects),
    Nonempty (IsLimit c) ∧
      ∃ (e : X ≅ c.pt) (d : objects i ≅ Y),
        e.hom ≫ c.π.app (Discrete.mk i) ≫ d.hom = f

theorem main : ∀ {C : Type*} [Category* C] [Abelian C] {X Y : C} (f : X ⟶ Y),
    ProductProjection f ↔ IsSplitEpi f := by
  sorry

end OMA.S_mo_438153
