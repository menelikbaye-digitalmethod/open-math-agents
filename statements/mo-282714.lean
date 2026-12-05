import Mathlib

/-! # Is this Frobenius Monad left exact? Does it preserve equalizers?
https://mathoverflow.net/questions/282714

The result applies to any Frobenius monad, in particular the example on Hilb.
Use a monad with counit and comultiplication on the same endofunctor; of the
comonad and Frobenius axioms only the two counit laws and the equality of the
two mixed composites are needed. In the dagger formulation the extra maps
are the adjoints of the unit and multiplication.
-/

open CategoryTheory CategoryTheory.Limits
universe u v
namespace OMA.S_mo_282714

theorem main :
    ∀ (C : Type u) [Category.{v} C] (T : Monad C)
      (ε : T.toFunctor ⟶ 𝟭 C) (δ : T.toFunctor ⟶ T.toFunctor ⋙ T.toFunctor),
      (∀ X, δ.app X ≫ ε.app (T.obj X) = 𝟙 (T.obj X)) →
      (∀ X, δ.app X ≫ T.map (ε.app X) = 𝟙 (T.obj X)) →
      (∀ X, T.map (δ.app X) ≫ T.μ.app (T.obj X) = δ.app (T.obj X) ≫ T.map (T.μ.app X)) →
      PreservesFiniteLimits T.toFunctor ∧ PreservesLimitsOfShape WalkingParallelPair T.toFunctor := by
  sorry
end OMA.S_mo_282714
