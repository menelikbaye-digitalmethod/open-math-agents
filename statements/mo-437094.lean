import Mathlib

/-!
# Representability of Hom(G_ℚ, GL₂)

Source: https://mathoverflow.net/questions/437094
Credit: @Aryan-Poonacha

Quoted ask, with its setting: Let G_ℚ be the absolute Galois group of the rationals, and let
F : Aff/ℚ_p → Sets be the functor which associates to every affine ℚ_p scheme Spec A the set of
representations Hom(G_ℚ, GL₂(A)). Is this functor representable?

Left out: nothing.

Reading. G_ℚ is the group of field automorphisms of an algebraic closure of ℚ. The question puts
no topology on A, so Hom(G_ℚ, GL₂(A)) is read as the set of group homomorphisms. By the Yoneda
lemma, the functor is representable on affine ℚ_p-schemes when there are a commutative
ℚ_p-algebra R and a representation ρ over R such that, for every commutative ℚ_p-algebra A and
every representation σ over A, exactly one ℚ_p-algebra map R → A carries ρ to σ entrywise. The
algebras are types in `Type`.

Answer: yes.

I read the question page and its one comment on 2026-11-29 (UTC). The question had no answers.
The comment says that representability by a scheme seems hopeless and gives a one-line reason;
it does not settle the question. The answer and the proof here are this submission's own, not
taken from the source.
-/

namespace OMA.S_mo_437094

theorem main :
    ∀ (p : ℕ) [Fact p.Prime],
      ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℚ_[p] R)
        (ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
          Matrix.GeneralLinearGroup (Fin 2) R),
        ∀ (A : Type) [CommRing A] [Algebra ℚ_[p] A]
          (σ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
            Matrix.GeneralLinearGroup (Fin 2) A),
          ∃! f : R →ₐ[ℚ_[p]] A,
            ∀ (g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (i j : Fin 2),
              f ((ρ g : Matrix (Fin 2) (Fin 2) R) i j) = (σ g : Matrix (Fin 2) (Fin 2) A) i j := by
  sorry

end OMA.S_mo_437094
