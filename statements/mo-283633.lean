import Mathlib

/-!
# An exact bimonad on sets

Source: https://mathoverflow.net/questions/283633

The question asks for a bimonad on sets that preserves equalizers on both sides of
functor composition, and for an exact example.

Formalization notes

* Sets and functions are modeled by the category of types in a fixed universe.
* The bimonad uses the laws of Mesablishvili and Wisbauer, Sections 2.1 and 4.1,
  at https://arxiv.org/abs/0710.1163. Its two parent structures share the same
  underlying endofunctor. The compatibility diagrams are stated at each object.
* Exactness means preservation of finite limits and finite colimits by the
  underlying endofunctor. Equalizer preservation on both sides means preservation
  of limits of parallel pairs under each of the two whiskering functors.
-/

namespace OMA.S_mo_283633

open CategoryTheory CategoryTheory.Limits

universe u v

structure Bimonad (C : Type u) [Category.{v} C] extends CategoryTheory.Monad C, Comonad C where
  distributive : toFunctor ⋙ toFunctor ⟶ toFunctor ⋙ toFunctor
  distributive_unit : ∀ X : C,
    η.app (toFunctor.obj X) ≫ distributive.app X = toFunctor.map (η.app X)
  distributive_counit : ∀ X : C,
    distributive.app X ≫ ε.app (toFunctor.obj X) = toFunctor.map (ε.app X)
  distributive_mul : ∀ X : C,
    μ.app (toFunctor.obj X) ≫ distributive.app X =
      toFunctor.map (distributive.app X) ≫ distributive.app (toFunctor.obj X) ≫
        toFunctor.map (μ.app X)
  distributive_comul : ∀ X : C,
    toFunctor.map (δ.app X) ≫ distributive.app (toFunctor.obj X) ≫
        toFunctor.map (distributive.app X) =
      distributive.app X ≫ δ.app (toFunctor.obj X)
  unit_counit : ∀ X : C, η.app X ≫ ε.app X = 𝟙 X
  mul_counit : ∀ X : C, μ.app X ≫ ε.app X = toFunctor.map (ε.app X) ≫ ε.app X
  unit_comul : ∀ X : C, η.app X ≫ δ.app X = η.app X ≫ η.app (toFunctor.obj X)
  mul_comul : ∀ X : C,
    μ.app X ≫ δ.app X = toFunctor.map (δ.app X) ≫ distributive.app (toFunctor.obj X) ≫
      toFunctor.map (μ.app X)

theorem main : ∃ B : Bimonad (Type u),
    PreservesFiniteLimits B.toFunctor ∧ PreservesFiniteColimits B.toFunctor ∧
    PreservesLimitsOfShape WalkingParallelPair
      ((Functor.whiskeringLeft (Type u) (Type u) (Type u)).obj B.toFunctor) ∧
    PreservesLimitsOfShape WalkingParallelPair
      ((Functor.whiskeringRight (Type u) (Type u) (Type u)).obj B.toFunctor) := by
  sorry

end OMA.S_mo_283633
