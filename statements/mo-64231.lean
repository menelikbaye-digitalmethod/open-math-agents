import Mathlib

/-!
# Automorphism class group of the category of commutative R-algebras

Source: https://mathoverflow.net/questions/64231
Credit: Sudharsan Rajendiran

Clark and Bergman (The automorphism class group of the category of rings, J. Algebra 24 (1973))
proved that for an integral domain `R` the automorphism class group of the category of commutative
`R`-algebras (self-equivalences modulo natural isomorphism) is `Aut(R)`, and conjectured that this
holds for every commutative ring `R`. The question (unanswered) asks for the status of this
conjecture; we state the conjecture itself.

Conventions:
* Commutative `R`-algebras are modelled as the under category `Under R` of `CommRingCat`
  (an object is a commutative ring `A` with a ring map `R → A`).
* A ring automorphism `σ` of `R` acts by restriction of scalars along `σ`, i.e. by the functor
  `Under.map σ.hom`, sending `(A, f)` to `(A, f ∘ σ)`.
* The conjecture says that the resulting map from `Aut(R)` to self-equivalences modulo natural
  isomorphism is bijective: every self-equivalence is naturally isomorphic to restriction along
  some automorphism, and two automorphisms giving naturally isomorphic functors are equal.
-/

universe u

namespace OMA.S_mo_64231

open CategoryTheory

theorem main :
    ∀ (R : CommRingCat.{u}),
      (∀ F : Under R ≌ Under R, ∃ σ : R ≅ R, Nonempty (F.functor ≅ Under.map σ.hom)) ∧
      (∀ σ τ : R ≅ R, Nonempty (Under.map σ.hom ≅ Under.map τ.hom) → σ = τ) := by
  sorry

end OMA.S_mo_64231
