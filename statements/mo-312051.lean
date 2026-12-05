import Mathlib

/-!
# Virtual generators without a real generator

Source: https://mathoverflow.net/questions/312051

In MathOverflow question 312051 (Virtual generators), a virtual (strong) generator on a
category `K` is defined as a faithful (and conservative) functor `U : K ⥤ Set` preserving
connected limits. Question Q1 asks whether there exists a category admitting a virtual generator
that has no real generator.

Formalization choices:
- `K : Type 1` with `Category.{0} K` is a locally small category, and `U : K ⥤ Type` is a
  functor into the category of small sets.
- Conservative is `U.ReflectsIsomorphisms`.
- Preserving small connected limits is `∀ (J : Type) [SmallCategory J] [IsConnected J],
  Limits.PreservesLimitsOfShape J U`.
- Having no real generator (not even a small separating set) is expressed as
  `¬ ∃ S : ObjectProperty K, Small.{0} S.FullSubcategory ∧ S.IsSeparating`.
- `main` asserts the positive answer: such a `(K, U)` exists.
-/

namespace OMA.S_mo_312051

open CategoryTheory

/-- There exists a locally small category `K` and a faithful, conservative functor `U : K ⥤ Type`
preserving all small connected limits such that `K` has no small separating set. -/
theorem main :
    ∃ (K : Type 1) (_ : Category.{0} K) (U : K ⥤ Type),
      U.Faithful ∧
      U.ReflectsIsomorphisms ∧
      (∀ (J : Type) [SmallCategory J] [IsConnected J], Limits.PreservesLimitsOfShape J U) ∧
      ¬ ∃ S : ObjectProperty K, Small.{0} S.FullSubcategory ∧ S.IsSeparating := by
  sorry

end OMA.S_mo_312051
