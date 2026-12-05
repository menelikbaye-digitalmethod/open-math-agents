import Mathlib

/-!
# Free functors having a left adjoint

Source: https://mathoverflow.net/questions/259261

For a monad on a category, the question asks when the free functor into the category
of algebras has a left adjoint. The answer gives a necessary condition: the monad's
underlying endofunctor has a left adjoint. It also gives the converse when the
base category has coequalizers.

Formalization notes:
* `T.free` is the free functor into Mathlib's category of Eilenberg–Moore algebras.
* `IsRightAdjoint` means that a left adjoint exists. The first implication is
  unconditional, while `HasCoequalizers C` appears only in the converse.
-/

namespace OMA.S_mo_259261

open CategoryTheory CategoryTheory.Limits

universe v u

theorem main : ∀ {C : Type u} [Category.{v} C] (T : Monad C),
    (T.free.IsRightAdjoint → (T : C ⥤ C).IsRightAdjoint) ∧
    (HasCoequalizers C → (T : C ⥤ C).IsRightAdjoint → T.free.IsRightAdjoint) := by
  sorry

end OMA.S_mo_259261
