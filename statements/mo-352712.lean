import Mathlib

/-!
# Describing modifications using limits

Source: https://mathoverflow.net/questions/352712

Given parallel pseudonatural transformations between pseudofunctors on small
bicategories, can their modifications be described by an end formula?

## Formalization notes

The indexing category has a node for each object and each 1-cell of the source
bicategory, with two maps from the endpoint nodes into each 1-cell node.
An object node carries the set of 2-cells between the components at that
object. A 1-cell node carries the set of 2-cells between the opposite corners
of the naturality square. Its two incoming maps are whiskering followed or
preceded by the respective pseudonaturality 2-cell.

The formula uses the ordinary set-valued end on this incidence category, with
constant contravariant variable. It asks for a bijection whose projections at
the object nodes are the original components of a modification. Universe lifts
only place all the sets in a universe where this end exists.
-/

namespace OMA.S_mo_352712

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor
open Bicategory
open scoped Pseudofunctor.StrongTrans

universe u v w u' v' w'

def incidence (C : Type u) [Bicategory.{w, v} C] : MulticospanShape where
  L := C
  R := Σ X Y : C, X ⟶ Y
  fst f := f.1
  snd f := f.2.1

variable {C : Type u} [Bicategory.{w, v} C]
variable {D : Type u'} [Bicategory.{w', v'} D]
variable {F G : Pseudofunctor C D}

abbrev cells (a b : F ⟶ G) : MulticospanIndex (incidence C) (Type (max u v w')) where
  left X := ULift.{max u v} (a.app X ⟶ b.app X)
  right f := ULift.{max u v} (F.map f.2.2 ≫ a.app f.2.1 ⟶ b.app f.1 ≫ G.map f.2.2)
  fst f := TypeCat.ofHom fun h => ⟨(a.naturality f.2.2).hom ≫ h.down ▷ G.map f.2.2⟩
  snd f := TypeCat.ofHom fun h => ⟨F.map f.2.2 ◁ h.down ≫ (b.naturality f.2.2).hom⟩

abbrev endDiagram (a b : F ⟶ G) :
    (WalkingMulticospan (incidence C))ᵒᵖ ⥤ WalkingMulticospan (incidence C) ⥤
      Type (max u v w') :=
  (Functor.const _).obj (cells a b).multicospan

theorem main :
    ∀ {C : Type u} [Bicategory.{w, v} C] {D : Type u'} [Bicategory.{w', v'} D]
      {F G : Pseudofunctor C D} (a b : F ⟶ G),
      ∃ e : StrongTrans.Modification a b ≃ end_ (endDiagram a b),
        ∀ (m : StrongTrans.Modification a b) (X : C),
          end_.π (endDiagram a b) (WalkingMulticospan.left X) (e m) = ULift.up (m.app X) := by
  sorry

end OMA.S_mo_352712
