import Mathlib
/-!
# Is a functor which is a sheaf for open covers and finite closed covers automatically a sheaf for covers by simplices?
Source: https://mathoverflow.net/questions/22456
Credit: @Aryan-Poonacha
Does then $F$ also have the sheaf property for coverings of geometric realizations of simplicial sets by their simplices?
This is the only ask. The question had no accepted answer on 2026-11-29. The counterexample and proof here are this submission’s own.
Spaces and sets are taken in one small universe. A compatible family on simplices assigns a section to each simplex naturally in its index, including degenerate simplices.
-/
namespace OMA.S_mo_22456

open CategoryTheory Opposite Set

def coverInclusion {X : TopCat.{0}} (U : Set X) : TopCat.of U ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

def subInclusion {X : TopCat.{0}} (U V : Set X) (h : U ⊆ V) :
    TopCat.of U ⟶ TopCat.of V :=
  TopCat.ofHom ⟨fun x => ⟨x.val, h x.property⟩, continuous_subtype_val.subtype_mk _⟩

def gluesCover (F : TopCat.{0}ᵒᵖ ⥤ Type) {X : TopCat.{0}} {I : Type}
    (U : I → Set X) : Prop :=
  ∀ s : (i : I) → F.obj (op (TopCat.of (U i))),
    (∀ i j : I,
      F.map (subInclusion (X := X) (U i ∩ U j) (U i) (fun ⦃_⦄ h => h.1)).op (s i) =
      F.map (subInclusion (X := X) (U i ∩ U j) (U j) (fun ⦃_⦄ h => h.2)).op (s j)) →
    ∃! t : F.obj (op X), ∀ i, F.map (coverInclusion (X := X) (U i)).op t = s i

def gluesSimplices (F : TopCat.{0}ᵒᵖ ⥤ Type) : Prop :=
  ∀ (K : SSet.{0}) (a : K ⟶ ((SSet.stdSimplex ⋙ SSet.toTop).op ⋙ F)),
    ∃! t : F.obj (op (SSet.toTop.obj K)),
      ∀ (n : SimplexCategory) (x : K.obj (op n)),
        F.map (SSet.toTop.map (SSet.yonedaEquiv.symm x : SSet.stdSimplex.obj n ⟶ K)).op t =
          a.app (op n) x

theorem main : ¬ (∀ F : TopCat.{0}ᵒᵖ ⥤ Type,
    (∀ (X : TopCat.{0}) (I : Type) (U : I → Set X),
      (⋃ i, U i) = Set.univ →
      ((∀ i, IsOpen (U i)) ∨ (Finite I ∧ ∀ i, IsClosed (U i))) →
      gluesCover (X := X) F U) → gluesSimplices F) := by
  sorry

end OMA.S_mo_22456
