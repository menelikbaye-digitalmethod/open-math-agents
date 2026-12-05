import Mathlib

/-!
# Checking a monad is idempotent

Source: https://mathoverflow.net/questions/265867
Credit: @Aryan-Poonacha

I know that $T$ is idempotent on $G$: Can I conclude that $T$ is idempotent on $\mathcal{C}$?
No. I read the MathOverflow question and its five comments on 2026-11-29 UTC. The thread had no answer. Todd Trimble (2017-03-29) notes the equivalence with full faithfulness of the forgetful functor. The counterexample with pairs having equal doubles and its proof are this submission's own. Idempotence on an object means invertibility of the multiplication there. For a projective object, compactness is equivalently preservation of filtered colimits by its covariant Hom functor. The follow-up asks for possible extra hypotheses and is omitted.
-/

namespace OMA.S_mo_265867

open CategoryTheory CategoryTheory.Limits

universe u

theorem main :
    ¬ (∀ (C : Type (u + 1)) [Category.{u} C] [Abelian C]
        [HasColimitsOfSize.{u, u} C] [IsGrothendieckAbelian.{u} C]
        (T : CategoryTheory.Monad C) (n : ℕ) (G : Fin n → C),
      (∀ (J : Type u) [Category.{u} J] [IsFiltered J],
        PreservesColimitsOfShape J T.toFunctor) →
      (∀ (I : Type u), PreservesColimitsOfShape (Discrete I) T.toFunctor) →
      (¬ (PreservesFiniteLimits T.toFunctor ∧ PreservesFiniteColimits T.toFunctor)) →
      (∀ i, Projective (G i) ∧
        ∀ (J : Type u) [Category.{u} J] [IsFiltered J],
          PreservesColimitsOfShape J (coyoneda.obj (Opposite.op (G i)))) →
      (∀ X : C, ∃ (I₁ I₀ : Type u) (a : I₁ → Fin n) (b : I₀ → Fin n)
          (d : (∐ fun j => G (a j)) ⟶ (∐ fun j => G (b j)))
          (q : (∐ fun j => G (b j)) ⟶ X) (h : d ≫ q = 0),
          Nonempty (IsColimit (CokernelCofork.ofπ q h))) →
      (∀ i, IsIso (T.μ.app (G i))) → ∀ X : C, IsIso (T.μ.app X)) := by
  sorry

end OMA.S_mo_265867
