import Mathlib

/-!
# The rigid tensor adjunction on Yoneda extensions

Source: https://mathoverflow.net/questions/389104

The question asks for the short exact sequence representing the image of
an extension of Y by X under the isomorphism from Ext¹(Y,X) to
Ext¹(𝟙,X ⊗ Yᘁ) induced by the rigid tensor adjunction.

Formalization notes:
* The category is abelian and rigid. The chosen right dual gives the
  coevaluation from the tensor unit to Y ⊗ Yᘁ.
* The middle object is the pullback of E ⊗ Yᘁ → Y ⊗ Yᘁ along
  coevaluation. The right map is its projection to the tensor unit.
  The left map is the lift of i tensored with the right dual and the
  zero map to the unit.
* Mathlib encodes the Yoneda class of a short exact sequence as
  `ShortComplex.ShortExact.extClass`. The additive equivalence is
  specified by its action on all such classes.
-/

namespace OMA.S_mo_389104

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.ExactPairing CategoryTheory.Abelian

universe v u

theorem main : ∀ {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
    [RigidCategory C] (X Y : C),
    letI := HasExt.standard C
    ∃ n : Ext Y X 1 ≃+ Ext (𝟙_ C) (X ⊗ Yᘁ) 1,
      ∀ {E : C} (i : X ⟶ E) (p : E ⟶ Y) (w : i ≫ p = 0)
        (h : (ShortComplex.mk i p w).ShortExact),
        let q := p ▷ Yᘁ
        let c := coevaluation Y Yᘁ
        ∃ (j : X ⊗ Yᘁ ⟶ pullback q c) (w' : j ≫ pullback.snd q c = 0)
          (h' : (ShortComplex.mk j (pullback.snd q c) w').ShortExact),
          j ≫ pullback.fst q c = i ▷ Yᘁ ∧ n h.extClass = h'.extClass := by
  sorry

end OMA.S_mo_389104
