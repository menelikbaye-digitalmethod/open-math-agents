import Mathlib

/-!
# The lifted extension in the Auslander–Buchweitz diagram

Source: https://mathoverflow.net/questions/393400

Given short exact sequences from A to B to C and from Y_A to X_A to A,
assume that the map on Ext¹ induced by X_A to A is an isomorphism.
How can one construct the middle term Z of the lifted extension?

## Formalization notes

The answer identifies B as the pushout of the lifted extension along
X_A to A. The top row has the original quotient C, with identity on C.
The middle column starts with the composite Y_A to X_A to Z, so the
square with the identity of Y_A also commutes. Short complexes encode
all nontrivial rows and columns. The approximation context supplies
the given short exact sequence and the Ext¹ hypothesis. The statement
uses the standard universe for Ext and applies to any abelian category.
-/

namespace OMA.S_mo_393400

open CategoryTheory CategoryTheory.Abelian

universe u v

theorem main :
    ∀ {D : Type u} [Category.{v} D] [Abelian D]
      (S : ShortComplex D) (hS : S.ShortExact)
      {Y X : D} (i : Y ⟶ X) (p : X ⟶ S.X₁) (hi : i ≫ p = 0),
      (ShortComplex.mk i p hi).ShortExact →
        letI : HasExt.{max u v} D := HasExt.standard D
        Function.Bijective (fun e : Ext S.X₃ X 1 => e.comp (Ext.mk₀ p) (add_zero 1)) →
        ∃ (Z : D) (j : X ⟶ Z) (q : Z ⟶ S.X₃) (k : Z ⟶ S.X₂)
          (hj : j ≫ q = 0) (hk : (i ≫ j) ≫ k = 0),
          (ShortComplex.mk j q hj).ShortExact ∧
          (ShortComplex.mk (i ≫ j) k hk).ShortExact ∧
          k ≫ S.g = q ∧ IsPushout j p k S.f := by
  sorry

end OMA.S_mo_393400
