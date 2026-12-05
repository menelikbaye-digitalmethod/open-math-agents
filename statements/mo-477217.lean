import Mathlib

/-!
# When a fully faithful functor from an abelian category to itself will be an equivalence

Source: https://mathoverflow.net/questions/477217
Credit: @thomasfredrickson

Known result: R. van Dobben de Bruyn gave a counterexample in a comment,
https://mathoverflow.net/questions/477217/#comment1241245_477217
(finite-dimensional graded vector spaces, reindexed along an injective, non-surjective map of
the grading set). This file states the general claim; it is not presented as new.

The post asks: for an abelian category `A` and a fully faithful functor `i : A ⥤ A`, is `i` an
equivalence? It suggests this holds for nice `A` (vector spaces) and asks whether it can fail in
general (the post says: maybe there exist some counterexamples). `main` is the general claim, for every
abelian category.

Formalization notes:
* An abelian category is a type `C : Type 1` with morphisms in `Type 0` (`Category.{0} C`),
  as for module categories `ModuleCat.{0} R`, together with Mathlib's `Abelian C`.
* As in the post, `F` is any functor; no additivity or exactness is assumed.
* Fully faithful is Mathlib's `F.Full` and `F.Faithful`; equivalence is `F.IsEquivalence`.
* The special case `A = Coh(X)` for a smooth projective complex variety is not addressed here.
-/

open CategoryTheory

namespace OMA.S_mo_477217

theorem main : ∀ (C : Type 1) [Category.{0} C] [Abelian C] (F : C ⥤ C) [F.Full] [F.Faithful],
    F.IsEquivalence := by
  sorry

end OMA.S_mo_477217
