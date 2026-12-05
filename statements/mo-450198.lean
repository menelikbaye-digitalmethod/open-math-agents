import Mathlib

/-!
# MathOverflow 450198

Source: https://mathoverflow.net/questions/450198

Let `F : A ⥤ B` be an exact functor of Grothendieck abelian categories.
If `F` preserves injective objects, does the induced exact functor
`K(A) ⥤ K(B)` send K-injective complexes to K-injective complexes?

K-injectivity is a property of cochain complexes (equivalently, of
objects of the homotopy category): a complex `L` is K-injective if
every morphism from an acyclic complex into `L` is homotopic to zero.
The functor on complexes is `F.mapHomologicalComplex (ComplexShape.up ℤ)`.
-/

open CategoryTheory CategoryTheory.Limits CochainComplex

namespace OMA.S_mo_450198

universe w v u v' u'

/-- If an exact functor of Grothendieck abelian categories preserves
injective objects, does it send K-injective cochain complexes to
K-injective ones? -/
theorem main :
    ∀ {A : Type u} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A]
      {B : Type u'} [Category.{v'} B] [Abelian B] [IsGrothendieckAbelian.{w} B]
      (F : A ⥤ B) [PreservesFiniteLimits F] [PreservesFiniteColimits F],
      (∀ (X : A), Injective X → Injective (F.obj X)) →
        ∀ (L : CochainComplex A ℤ),
          IsKInjective L →
            IsKInjective ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) := by
  sorry

end OMA.S_mo_450198
