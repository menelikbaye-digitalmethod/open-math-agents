import Mathlib

/-!
# Comparing two simplicial resolution in a model category

Source: https://mathoverflow.net/questions/303854
Credit: @xor2k

The question (MathOverflow 303854, 28 June 2018) reads:
  Suppose that is a nice model category M (cofibrantly generated,...).
  Suppose we have a two diagrams F, G : Delta^op -> M and a natural transformation nu : F -> G such
  that for any natural number n, nu_n : F(n) -> G(n) is a trivial cofibration. Is the induced map
  colim_{Delta^op} F -> colim_{Delta^op} G is a weak equivalence ?

What is stated: the claim that the answer is yes, for every model category M: for simplicial objects
F, G of M and a morphism nu : F -> G all of whose components are trivial cofibrations (cofibrations
that are weak equivalences), the induced map between the colimits is a weak equivalence.

Reading choices.
* Model category is Mathlib's `HomotopicalAlgebra.ModelCategory` (a closed model category in the
  sense of Quillen: finite limits and finite colimits, two out of three, retracts, lifting,
  factorizations that need not be functorial). The words nice and cofibrantly generated of the
  question are not hypotheses of the statement, because Mathlib has no notion of a cofibrantly
  generated model category attached to this class; a refutation therefore has to use a model
  category that is nice in the sense of the asker, and the header of the proof file says which one
  is used.
* Since Mathlib's model categories only have finite colimits, the colimits over Delta^op are not
  assumed to exist: the statement is about every pair of colimit cocones `cF` of `F` and `cG` of
  `G`, and the induced map is `hF.desc` of the cocone of `F` with point `cG.pt` and legs `nu` followed
  by the legs of `cG` (the unique map compatible with the legs and `nu`). Any two choices of
  colimit cocones give the same map up to isomorphisms, so this choice does not change the answer.
* Universes: the objects of M form a type in `Type 1` and the morphisms are in `Type`; this covers
  bounded below cochain complexes of modules in `Type` over a ring in `Type`.
-/

namespace OMA.S_mo_303854

open CategoryTheory Limits HomotopicalAlgebra

theorem main : ∀ (M : Type 1) [Category.{0} M] [ModelCategory M]
    (F G : SimplicialObject M) (ν : F ⟶ G),
    (∀ n : SimplexCategoryᵒᵖ, Cofibration (ν.app n) ∧ WeakEquivalence (ν.app n)) →
    ∀ (cF : Cocone F) (cG : Cocone G) (hF : IsColimit cF) (_ : IsColimit cG),
      WeakEquivalence (hF.desc (Cocone.mk cG.pt (ν ≫ cG.ι))) := by sorry

end OMA.S_mo_303854
