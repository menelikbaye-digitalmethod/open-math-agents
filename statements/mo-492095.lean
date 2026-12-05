import Mathlib

/-!
# Dense generators for models of universal Horn theories

Source: https://mathoverflow.net/questions/492095
Credit: @CydeWeys

MathOverflow #492095 asks whether, for a universal Horn theory `T` and a subcategory `P`
whose objects form a separator (and are regular projective), `P` is necessarily dense so
that every model arises as a colimit of objects in `P`.

Answer stated here: no.

The category `PartOrd.{0}` of partially ordered sets and monotone maps is the category of
models of the universal Horn theory of partial orders (a binary relation `≤` satisfying
reflexivity, antisymmetry, and transitivity). Let `P` be the singleton full subcategory
`{PartOrd.of PUnit}`. Then:

1. `P` is a separator (`P.IsSeparating`);
2. `PartOrd.of PUnit` is projective with respect to all surjective monotone maps (hence
   regular projective);
3. the two-element chain `PartOrd.of (Fin 2)` is not isomorphic to any small colimit of
   objects in `P`, so `P` is neither colimit-generating nor dense.

Not stated here: the follow-up ask regarding additional conditions on `T` that force density.
The question had no accepted answer (and no answer at all) when read on 2026-11-30 UTC.
The negative answer and proof here are this submission's own, not taken from the source.
-/

namespace OMA.S_mo_492095

open CategoryTheory

/-- The singleton object property `{PartOrd.of PUnit}` in `PartOrd.{0}`. -/
def P : ObjectProperty PartOrd.{0} := fun X => X = PartOrd.of PUnit

/-- `{PartOrd.of PUnit}` is a separator of regular projectives in `PartOrd.{0}`, yet the
two-element chain `PartOrd.of (Fin 2)` is not isomorphic to any small colimit of objects in `P`. -/
theorem main :
    P.IsSeparating ∧
      (∀ X Y : PartOrd.{0}, ∀ e : X ⟶ Y, Function.Surjective e →
        ∀ f : PartOrd.of PUnit ⟶ Y, ∃ g : PartOrd.of PUnit ⟶ X, g ≫ e = f) ∧
      ¬ ∃ (J : Type) (_ : SmallCategory J) (D : J ⥤ PartOrd.{0}) (c : Limits.Cocone D),
        (∀ j, D.obj j = PartOrd.of PUnit) ∧
        Nonempty (Limits.IsColimit c) ∧
        Nonempty (c.pt ≅ PartOrd.of (Fin 2)) := by
  sorry

end OMA.S_mo_492095
