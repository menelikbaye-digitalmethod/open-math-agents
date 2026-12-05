import Mathlib

/-!
# Ends as fixpoints, a different story?

Source: https://mathoverflow.net/questions/406909
Credit: @xor2k

The question (MathOverflow 406909) reads, in full (the integral sign with subscript C is written
`end F` here):
  Let F : C^op x C -> C be a bifunctor on a category such that end F exists.
  One can evaluate F on its end, i.e. look at the object F(end F, end F).
  What can be said about this object? Is it always the case that F(end F, end F) ≅ end F, i.e. that
  end F is a solution for the 'fixpoint equation' F(T,T) ≅ T?
  I have only thought very superficially about this question (for the hom-functors of a few
  monoidal categories, the end of F is a fixpoint), and since it has absolutely no further
  motivation, I'll leave it as a toy for whoever is interested.

What is stated: the yes-or-no question
  Is it always the case that F(end F, end F) ≅ end F
as the assertion that it always holds: for every category `C` and every bifunctor `F` from
`C^op x C` to `C` whose end exists, the object `F (end F, end F)` is isomorphic to `end F`.
The open-ended sentence `What can be said about this object?` is not stated.

Reading choices.
* The bifunctor is given in curried form, `F : Cᵒᵖ ⥤ C ⥤ C`, because Mathlib defines ends
  (`CategoryTheory.Limits.end_`, `HasEnd`, wedges) for curried functors; `F (c, d)` is
  `(F.obj (op c)).obj d`. Functors out of the product `Cᵒᵖ × C` and curried functors correspond
  to each other (currying is an equivalence of the functor categories) and have the same wedges.
* `such that end F exists` is the hypothesis `[HasEnd F]`, and `end F` is Mathlib's `end_ F`, a
  chosen end. Any two ends of `F` are isomorphic and `F` sends isomorphisms to isomorphisms, so
  the truth of the statement does not depend on the choice.
* `≅` is an isomorphism in `C`; `Nonempty` asserts that one exists.
* `always` is read as: for all categories (objects and morphisms in arbitrary universes `u`, `v`)
  and all such bifunctors. The post puts no further condition on `C` or `F` (no monoidal or closed
  structure, no completeness); the cases the asker says were looked at are hom-functors of a few
  monoidal categories.

Truth value: the statement is false. In the poset `0 < 1` seen as a category, let
`F (c, d) = not c` (contravariant in `c`, constant in `d`; it is the internal hom `[c, 0]` of this
cartesian closed poset). An end of `F` in a poset is the meet of the values `F (c, c)`, here the
meet of `F (0, 0) = 1` and `F (1, 1) = 0`, which is `0`; but `F (0, 0) = 1` is not isomorphic to
`0`. (For the internal hom `[c, d]` itself the end is `1` and `[1, 1] = 1`, in agreement with what
the asker observed.) The claim also fails in the category of sets, for `F (c, d) = d + 1` (disjoint
union with a point): the end has one element, so `F` of it has two; this second example is not
formalized.

The page had no answer in the public data dump of April 2024; later answers and edits were not
seen.
-/

namespace OMA.S_mo_406909

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

/-- For every category `C` and every bifunctor `F : Cᵒᵖ ⥤ C ⥤ C` that has an end, the value of `F`
at the pair `(end F, end F)` is isomorphic to `end F`. -/
theorem main :
    ∀ (C : Type u) [Category.{v} C] (F : Cᵒᵖ ⥤ C ⥤ C) [HasEnd F],
      Nonempty ((F.obj (op (end_ F))).obj (end_ F) ≅ end_ F) := by
  sorry

end OMA.S_mo_406909
