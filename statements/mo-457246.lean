import Mathlib

/-!
# Faithful bicartesian closed functor from the free bicartesian closed category to Set

Question: does there exist a faithful bicartesian closed functor from the freely generated
bicartesian closed category `B` (on no generators) to `Set`?

Formalized here:
- A bicartesian closed category is a category equipped with `CartesianMonoidalCategory`,
  `MonoidalClosed`, and `Limits.HasFiniteCoproducts`.
- A bicartesian closed functor (`IsBCCCFunctor`) preserves finite products, finite coproducts,
  and exponentials (`MonoidalClosedFunctor`).
- A small bicartesian closed category `B` is biinitial (`IsBiinitialBCCC`) if for every small
  bicartesian closed category `C`, there exists a bicartesian closed functor `B ⥤ C` and any
  two such functors are naturally isomorphic.
- `main` asserts both that a small biinitial bicartesian closed category exists and that every
  such category admits a fully faithful (in particular faithful) bicartesian closed functor
  to `Type` (`Set`).

Source: https://mathoverflow.net/questions/457246
-/

namespace OMA.S_mo_457246

open CategoryTheory

universe v u u'

/-- A functor between bicartesian closed categories is a bicartesian closed functor if it
preserves finite products, finite coproducts, and exponentials. -/
structure IsBCCCFunctor {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] [MonoidalClosed C] [Limits.HasFiniteCoproducts C]
    {D : Type u'} [Category.{v} D]
    [CartesianMonoidalCategory D] [MonoidalClosed D] [Limits.HasFiniteCoproducts D]
    (F : C ⥤ D) : Prop where
  preservesFiniteProducts : Limits.PreservesFiniteProducts F
  preservesFiniteCoproducts : Limits.PreservesFiniteCoproducts F
  monoidalClosedFunctor :
    letI := preservesFiniteProducts
    MonoidalClosedFunctor F

/-- A small bicartesian closed category `B` is biinitial (freely generated on no generators)
if every small bicartesian closed category `C` admits a bicartesian closed functor `B ⥤ C`
which is unique up to natural isomorphism. -/
def IsBiinitialBCCC (B : Type) [SmallCategory B]
    [CartesianMonoidalCategory B] [MonoidalClosed B] [Limits.HasFiniteCoproducts B] : Prop :=
  ∀ (C : Type) [SmallCategory C]
    [CartesianMonoidalCategory C] [MonoidalClosed C] [Limits.HasFiniteCoproducts C],
    (∃ F : B ⥤ C, IsBCCCFunctor F) ∧
    (∀ F₁ F₂ : B ⥤ C, IsBCCCFunctor F₁ → IsBCCCFunctor F₂ → Nonempty (F₁ ≅ F₂))

/-- There exists a small biinitial bicartesian closed category, and every small biinitial
bicartesian closed category admits a fully faithful bicartesian closed functor to `Type`. -/
theorem main :
    (∃ (B : Type) (_ : SmallCategory B) (_ : CartesianMonoidalCategory B)
        (_ : MonoidalClosed B) (_ : Limits.HasFiniteCoproducts B),
        IsBiinitialBCCC B) ∧
    (∀ (B : Type) [SmallCategory B] [CartesianMonoidalCategory B]
        [MonoidalClosed B] [Limits.HasFiniteCoproducts B],
        IsBiinitialBCCC B →
        ∃ F : B ⥤ Type, IsBCCCFunctor F ∧ F.Full ∧ F.Faithful) := by
  sorry

end OMA.S_mo_457246
