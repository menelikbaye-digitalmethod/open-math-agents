import Mathlib

/-!
# mo-418389: is a presheaf category comonadic over the algebras of a strongly cartesian monad?

Source: https://mathoverflow.net/questions/418389
Credit: @thomasfredrickson

Known result: varkor answered yes in the accepted answer to this question
(https://mathoverflow.net/questions/418389), deducing it from Proposition 3.21 of
B. Mesablishvili, Monads of effective descent type and comonadicity. This file formalizes the
question's Question 1.

Question 1 (Tim Campion). Let `C` be a small category and `T` a strongly cartesian monad on the
presheaf category `Ĉ`. Does the free `T`-algebra functor `F : Ĉ → Alg(T)` exhibit `Ĉ` as the
category of coalgebras for the induced comonad `FU` on `Alg(T)`?

Formalization notes.
* Small category: `C : Type u` with `SmallCategory C`; the presheaf category is `Cᵒᵖ ⥤ Type u`.
* Strongly cartesian, with the definition given in the post: the underlying functor of `T`
  preserves connected limits (here: limits of every small connected shape `J : Type u`,
  `SmallCategory J`, `IsConnected J`), and every naturality square of the unit `η` and of the
  multiplication `μ` is a pullback square.
* `F` is `T.free : Ĉ ⥤ T.Algebra`, with the free-forgetful adjunction `T.adj : F ⊣ U`.
  `F` exhibits `Ĉ` as the category of coalgebras of the comonad `FU` exactly when the comparison
  functor `Comonad.comparison T.adj : Ĉ ⥤ Coalgebra (FU)` is an equivalence.
* `main` asserts that the answer to Question 1 is yes.
-/

namespace OMA.S_mo_418389

open CategoryTheory CategoryTheory.Limits

universe u

theorem main : ∀ (C : Type u) [SmallCategory C] (T : Monad (Cᵒᵖ ⥤ Type u)),
    (∀ (J : Type u) [SmallCategory J] [IsConnected J], PreservesLimitsOfShape J T.toFunctor) →
    (∀ ⦃X Y : Cᵒᵖ ⥤ Type u⦄ (f : X ⟶ Y), IsPullback f (T.η.app X) (T.η.app Y) (T.map f)) →
    (∀ ⦃X Y : Cᵒᵖ ⥤ Type u⦄ (f : X ⟶ Y),
      IsPullback (T.map (T.map f)) (T.μ.app X) (T.μ.app Y) (T.map f)) →
    (Comonad.comparison T.adj).IsEquivalence := by
  sorry

end OMA.S_mo_418389
