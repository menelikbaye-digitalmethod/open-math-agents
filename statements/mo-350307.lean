import Mathlib

/-!
# Compact morphisms and reflexive objects for a monad

Source: https://mathoverflow.net/questions/350307
Credit: @harryxo

The source asks for a counterexample to factorization through a reflexive
object. The category has all small limits and colimits, the unit of the
monad is componentwise monic, and the functor preserves and reflects
monomorphisms.

Formalization notes:
* Small diagrams have object and morphism types in universe zero. The
  category may have an object type in universe one.
* The first existential factorization is precisely compactness: the
  image of the morphism under the monad factors through the unit at
  its target.
* An object is reflexive when the component of the unit there is an
  isomorphism. The last conjunct asserts that no such object is an
  intermediate object in a factorization of the original morphism.
-/

namespace OMA.S_mo_350307

open CategoryTheory CategoryTheory.Limits

theorem main :
    ∃ (C : Type 1) (category : Category.{0} C),
      letI := category
      HasLimits C ∧ HasColimits C ∧
      ∃ T : CategoryTheory.Monad C,
        (∀ a : C, Mono (T.η.app a)) ∧
        T.toFunctor.PreservesMonomorphisms ∧
        T.toFunctor.ReflectsMonomorphisms ∧
        ∃ (a b : C) (f : a ⟶ b),
          (∃ h : T.obj a ⟶ b, h ≫ T.η.app b = T.map f) ∧
          ¬ ∃ c : C, IsIso (T.η.app c) ∧
            ∃ (g : a ⟶ c) (k : c ⟶ b), g ≫ k = f := by
  sorry

end OMA.S_mo_350307
