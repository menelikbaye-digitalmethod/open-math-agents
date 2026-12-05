import Mathlib

/-!
# Finite representation type of a tensor product

Source: https://mathoverflow.net/questions/273548
Credit: @brennanmceachran
-/

namespace OMA.S_mo_273548

open CategoryTheory
open scoped TensorProduct

universe u v w

/-- Finitely many isomorphism classes of indecomposable finitely generated
left modules. These are precisely the finite-dimensional representations
when the ring is a finite-dimensional algebra over a field. -/
def HasFiniteRepresentationType (R : Type u) [Ring R] : Prop :=
  ∃ (n : ℕ) (representatives : Fin n → ModuleCat.{u} R),
    (∀ i, Module.Finite R (representatives i) ∧ Indecomposable (representatives i)) ∧
    ∀ M : ModuleCat.{u} R, Module.Finite R M → Indecomposable M →
      ∃ i, Nonempty (M ≅ representatives i)

/-- Every product of two elements of the Jacobson radical vanishes. -/
def RadicalSquareZero (R : Type*) [Ring R] : Prop :=
  ∀ a ∈ Ring.jacobson R, ∀ b ∈ Ring.jacobson R, a * b = 0

theorem main :
    ∀ (K : Type u) [Field K] (A : Type v) (B : Type w)
      [Ring A] [Ring B] [Algebra K A] [Algebra K B]
      [FiniteDimensional K A] [FiniteDimensional K B],
      HasFiniteRepresentationType (A ⊗[K] B) → RadicalSquareZero A ∨ RadicalSquareZero B := by
  sorry

end OMA.S_mo_273548
