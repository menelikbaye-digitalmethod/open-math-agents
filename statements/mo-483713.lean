import Mathlib

/-!
# Tensor product of two transcendental flat algebras is not a field?

Source: https://mathoverflow.net/questions/483713 (Jz Pan, 6 December 2024)
Credit: @sobrien032

> Let $A,B$ be flat $R$-algebras, both of them are transcendental over $R$ (which means that there are injective $R$-algebra homomorphisms $R[X]\hookrightarrow A$ and $R[X]\hookrightarrow B$). Is $A\otimes_RB$ not a field?

`main` states the affirmative answer.

Conventions:
* In the commutative-algebra reading, `R`, `A`, and `B` are arbitrary commutative rings with
  identity. `A` and `B` have the given `R`-algebra structures, and `Module.Flat` expresses
  flatness of each underlying `R`-module.
* `Polynomial R` is the polynomial ring `R[X]` in one indeterminate. The two existential
  hypotheses are the injective `R`-algebra homomorphisms in the question.
* `A ⊗[R] B` carries the usual tensor product ring structure. `IsField` requires a nontrivial
  ring, so the statement includes the zero ring convention and adds no nontriviality assumptions.
* The surrounding proof attempt, its request for suggestions, and the references to the field
  case are context for the assertion.
-/

namespace OMA.S_mo_483713

open scoped TensorProduct

/-- The tensor product of two flat transcendental algebras is not a field. -/
theorem main :
    ∀ (R : Type*) [CommRing R] (A : Type*) [CommRing A] (B : Type*) [CommRing B]
      [Algebra R A] [Algebra R B] [Module.Flat R A] [Module.Flat R B],
      (∃ f : Polynomial R →ₐ[R] A, Function.Injective f) →
      (∃ g : Polynomial R →ₐ[R] B, Function.Injective g) →
      ¬ IsField (A ⊗[R] B) := by
  sorry

end OMA.S_mo_483713
