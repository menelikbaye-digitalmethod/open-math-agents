import Mathlib

/-!
# Is the category of covering spaces always a topos?

Source: https://mathoverflow.net/questions/380555 (Chetan Vuppulury, CC BY-SA 4.0).
Credit: @jeremyfo

The source: for a nice (locally path connected, semi-locally simply connected) topological
space `X`, the category of covering spaces over `X` is equivalent to the functor category
`[Π₁(X), Set]`, where `Π₁(X)` is the fundamental groupoid. "In general, is the category of
covering spaces of a topological space always a presheaf category? [...] Grothendieck topos?
[...] Elementary topos?"

`main` states the positive answer to the last and weakest of the three: for every topological
space `X`, the category of covering spaces of `X` is an elementary topos. (A presheaf
category is a Grothendieck topos, and a Grothendieck topos is an elementary topos, so a
negative answer here is a negative answer to all three.)

Reading choices, where the source leaves something implicit:
* The category of covering spaces of `X` is the full subcategory of the category of spaces
  over `X` (`Over X` in `TopCat`) on the maps that are covering maps in Mathlib's sense
  (`IsCoveringMap`: every point of `X` has a neighbourhood evenly covered with a discrete
  fibre). The fibre may be empty and may vary from point to point, total spaces need not be
  connected, and the morphisms are all continuous maps over `X`.
* The covering spaces live in the same universe as `X`.
* An elementary topos is a category with finite limits, a subobject classifier and
  exponentials; the last is stated as: for every object `A` the functor `A × -` has a right
  adjoint.

Status (not part of the statement): no answer was posted. In the comments Maxime Ramzi notes
that the category is equivalent to locally constant sheaves on `X` and does not seem to
contain the subobject classifier of `Sh(X)`, and Simon Henry writes that he does not think the
category of covering spaces has this kind of property in general.

Not stated here: the presheaf category and Grothendieck topos versions, the requests for a
natural domain category or site, and results for special classes of spaces.
-/

namespace OMA.S_mo_380555

open CategoryTheory Limits

universe u

/-- The category of covering spaces of `X`: the full subcategory of spaces over `X` whose
structure map is a covering map. -/
abbrev Cov (X : TopCat.{u}) :=
  ObjectProperty.FullSubcategory (fun E : Over X => IsCoveringMap E.hom)

theorem main :
    ∀ X : TopCat.{u},
      ∃ (_ : HasFiniteLimits (Cov X)), HasSubobjectClassifier (Cov X) ∧
        ∀ A : Cov X, (prod.functor.obj A).IsLeftAdjoint := by
  sorry

end OMA.S_mo_380555
