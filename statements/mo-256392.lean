import Mathlib

/-!
# Is the category of endomaps isomorphic to the Eilenberg–Moore category of its monad?

Source: https://mathoverflow.net/questions/256392
Credit: @thomasfredrickson

Known result: Tim Campion remarked in a comment
(https://mathoverflow.net/questions/256392#comment631775_256392) that, writing down the
definitions, the comparison functor is an isomorphism; this file formalizes that answer.

The question: let `Endo` be the category of endomaps `f : A → A` of sets, with forgetful functor
`U : Endo → Set`. By Lawvere, `U` has a left adjoint `F` (Set has a natural numbers object), so
`T = U F` underlies a monad, and by Beck's theorem the category `Set^T` of `T`-algebras is
equivalent to `Endo`. The question asks whether `Endo` is in fact isomorphic to `Set^T`, i.e.
whether the equivalence given by Beck's theorem (the Eilenberg–Moore comparison functor) is an
isomorphism of categories.

`main` states: `U` has a left adjoint, and for every left adjoint `F ⊣ U` the comparison functor
`K : Endo → Set^T` (with `T` the monad of the adjunction) is an isomorphism of categories, that
is, bijective on objects, full and faithful (a functor is an isomorphism of categories exactly
when it is bijective on objects and fully faithful). In particular `Endo ≅ Set^T`.

Formalization notes.
* `Set` is `Type u`. `Endo` is `Endofunctor.Algebra (𝟭 (Type u))`: objects are a type `A` with a
  map `A ⟶ A`, morphisms are maps of carriers commuting with the endomaps. `U` is
  `Endofunctor.Algebra.forget`.
* For `adj : F ⊣ U`, the monad `T = U F` is `adj.toMonad`, `Set^T` is the Eilenberg–Moore category
  `adj.toMonad.Algebra`, and the comparison functor is `Monad.comparison adj`, sending `X` to the
  `T`-algebra `(U X, U ε_X)`.
-/

namespace OMA.S_mo_256392

open CategoryTheory

universe u

/-- The category of endomaps of sets: a set `A` together with a map `A → A`. -/
abbrev Endo := Endofunctor.Algebra (𝟭 (Type u))

/-- The forgetful functor `U : Endo → Set`. -/
abbrev U : Endo.{u} ⥤ Type u := Endofunctor.Algebra.forget (𝟭 (Type u))

/-- `U` has a left adjoint, and for every left adjoint `F ⊣ U` the Eilenberg–Moore comparison
functor `Endo ⥤ Set^T` is an isomorphism of categories (bijective on objects, full, faithful). -/
theorem main :
    (∃ F : Type u ⥤ Endo.{u}, Nonempty (F ⊣ U)) ∧
    ∀ (F : Type u ⥤ Endo.{u}) (adj : F ⊣ U),
      Function.Bijective (Monad.comparison adj).obj ∧
      (Monad.comparison adj).Full ∧ (Monad.comparison adj).Faithful := by
  sorry

end OMA.S_mo_256392
