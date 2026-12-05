import Mathlib

/-!
# A Kleisli category with equalizers that is not equivalent to the Eilenberg–Moore category

Source: https://mathoverflow.net/questions/320756
Credit: @thomasfredrickson

The question (prompted by Hosseini's paper "Equalizers in Kleisli categories", whose example of
sets and partial maps is equivalent to the category of algebras): give an example of a monad whose
Kleisli category has all equalizers but is not equivalent to the category of algebras of the monad.

Formalization notes:
* `main` asserts that such an example exists: a (locally small) category `C`, with objects in
  `Type 1` and morphisms in `Type 0`, and a monad `T` on `C`, such that the Kleisli category
  `Kleisli T` has all equalizers and admits no equivalence with the Eilenberg–Moore category
  `T.Algebra` (`IsEmpty (Kleisli T ≌ T.Algebra)`).
* "Not equivalent" is taken in the strongest sense: there is no equivalence of categories at all,
  not merely that the canonical comparison functor fails to be one.
-/

namespace OMA.S_mo_320756

open CategoryTheory CategoryTheory.Limits

theorem main :
    ∃ (C : Type 1) (_ : Category.{0} C) (T : Monad C),
      HasEqualizers (Kleisli T) ∧ IsEmpty (Kleisli T ≌ T.Algebra) := by
  sorry

end OMA.S_mo_320756
