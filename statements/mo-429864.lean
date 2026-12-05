import Mathlib

/-!
# Iterated weak left orthogonals `I^l, I^ll, I^lll, ...` can all be distinct

Source: https://mathoverflow.net/questions/429864

The question recalls from Hovey's book that `I^rlr = I^r` and `I^lrl = I^l` for every class
of morphisms `I` of a category, and asks: what other relations are there between the operations
of taking (weak) orthogonals? Are all `I^l, I^ll, I^lll, I^llll, ...` distinct in general?

Part formalized: the precise yes/no question at the end, `Are all I^l, I^ll, I^lll, ... distinct
in general?` (the first sentence, `what other relations are there`, is open-ended and is not a
single claim).

Conventions and reading choices.
* `I^l` is the weak left orthogonal of `I`: the class of morphisms having the left lifting
  property (existence of a diagonal filler, no uniqueness) with respect to every morphism of `I`.
  This is Mathlib's `CategoryTheory.MorphismProperty.llp`, and a class of morphisms is a
  `CategoryTheory.MorphismProperty C`.
* `I^ll = (I^l)^l`, and so on: the `k`-fold iterate, written `llp^[k] I`; the list in the
  question starts at `k = 1`, so the family is indexed by `n : ℕ` through `k = n + 1`.
* `distinct in general` is read as: no relation `I^(l^j) = I^(l^k)` with `j ≠ k` holds for all
  categories and all classes, in the strong form that a single category and a single class `I`
  exist for which the classes `I^l, I^ll, I^lll, ...` are pairwise distinct (the map
  `n ↦ llp^[n + 1] I` is injective). The reading `for every category and every class they are
  distinct` is not what is meant: it fails trivially (take the category with one object and one
  morphism).
* The witness category is asked for in the smallest universe (`C : Type`, hom-sets in `Type`),
  which is the strongest form of the existence claim.
-/

namespace OMA.S_mo_429864

open CategoryTheory

theorem main : ∃ (C : Type) (_ : Category.{0} C) (I : MorphismProperty C),
    Function.Injective (fun n : ℕ => (fun T : MorphismProperty C => T.llp)^[n + 1] I) := by sorry

end OMA.S_mo_429864
