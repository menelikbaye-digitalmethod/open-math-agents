import Mathlib

/-!
# Is a pseudomonic and pseudoepic functor necessarily an equivalence of categories?

Source: https://mathoverflow.net/questions/468334
Credit: @thomasfredrickson

Known result: answered on MathOverflow by varkor (accepted answer on the question page,
https://mathoverflow.net/questions/468334): the inclusion of a category into its Cauchy completion
is fully faithful, hence pseudomonic, and absolutely dense, hence pseudoepic, but it is an
equivalence only when the category is Cauchy complete. So the answer is no.

The question: a functor `F : C ⥤ D` is *pseudomonic* if for all functors `φ ψ : X ⥤ C`
(any category `X`):
* if `α β : φ ⟶ ψ` satisfy `id_F ⋆ α = id_F ⋆ β`, then `α = β`;
* every natural isomorphism `β : F ∘ φ ≅ F ∘ ψ` is `id_F ⋆ α` for some natural isomorphism
  `α : φ ≅ ψ`.
It is *pseudoepic* if the dual conditions hold, with `F` precomposed (functors `φ ψ : D ⥤ X`).
Must a pseudomonic and pseudoepic functor be an equivalence of categories?

Formalization notes:
* `id_F ⋆ α` (horizontal composite, `F` applied after `α`) is `Functor.whiskerRight α F`
  (and `Functor.isoWhiskerRight` for isomorphisms); the dual `α ⋆ id_F` is
  `Functor.whiskerLeft F α` (`Functor.isoWhiskerLeft`).
* Categories are taken in one universe: `C`, `D` and the test categories `X` all have objects
  and morphisms in `Type u`, i.e. pseudomonic and pseudoepic are the 2-categorical notions in
  the 2-category `Cat.{u, u}`.
* `main` is the claim that every pseudomonic and pseudoepic functor is an equivalence
  (`Functor.IsEquivalence`); the question asks whether it holds.
* The follow-up "how far from an equivalence can `F` be" is open-ended and not formalized.
-/

universe u

open CategoryTheory

namespace OMA.S_mo_468334

/-- `F` is pseudomonic: postcomposition with `F` is faithful on natural transformations and full
on natural isomorphisms, for functors out of every category `X`. -/
def Pseudomonic {C : Type u} [Category.{u} C] {D : Type u} [Category.{u} D] (F : C ⥤ D) :
    Prop :=
  ∀ (X : Type u) [Category.{u} X] (φ ψ : X ⥤ C),
    (∀ α β : φ ⟶ ψ, Functor.whiskerRight α F = Functor.whiskerRight β F → α = β) ∧
    (∀ β : φ ⋙ F ≅ ψ ⋙ F, ∃ α : φ ≅ ψ, β = Functor.isoWhiskerRight α F)

/-- `F` is pseudoepic: precomposition with `F` is faithful on natural transformations and full
on natural isomorphisms, for functors into every category `X`. -/
def Pseudoepic {C : Type u} [Category.{u} C] {D : Type u} [Category.{u} D] (F : C ⥤ D) :
    Prop :=
  ∀ (X : Type u) [Category.{u} X] (φ ψ : D ⥤ X),
    (∀ α β : φ ⟶ ψ, Functor.whiskerLeft F α = Functor.whiskerLeft F β → α = β) ∧
    (∀ β : F ⋙ φ ≅ F ⋙ ψ, ∃ α : φ ≅ ψ, β = Functor.isoWhiskerLeft F α)

theorem main :
    ∀ (C : Type u) [Category.{u} C] (D : Type u) [Category.{u} D] (F : C ⥤ D),
      Pseudomonic F → Pseudoepic F → F.IsEquivalence := by
  sorry

end OMA.S_mo_468334
