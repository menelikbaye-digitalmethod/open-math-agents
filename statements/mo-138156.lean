import Mathlib

/-!
# When is the tensor product of two simple modules simple?

Source: https://mathoverflow.net/questions/138156
Credit: @harryxo

Let M and N be simple modules over associative complex algebras A and B. The source asks
when their tensor product is simple over the tensor product algebra, beyond the case where
one algebra has a countable basis.

`main` gives an exact criterion. The tensor product is simple if and only if all module
endomorphisms of at least one factor are complex scalar multiples of the identity.
A disproof would give simple modules violating this equivalence.

Formalization notes:
* The algebras are associative unital rings over ℂ, and the modules are left modules with
  the compatible complex vector space structures. All four types may have arbitrary universes.
* The external module action is induced by the two given actions. On pure tensors it sends
  (a ⊗ b) and (m ⊗ n) to (a • m) ⊗ (b • n).
* The scalar endomorphism condition quantifies over linear endomorphisms for the corresponding
  algebra action and requires equality with complex scalar multiplication on every vector.
-/

namespace OMA.S_mo_138156

open scoped TensorProduct

variable {A B M N : Type*}
variable [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
variable [AddCommGroup M] [Module ℂ M] [Module A M] [IsScalarTower ℂ A M]
variable [AddCommGroup N] [Module ℂ N] [Module B N] [IsScalarTower ℂ B N]

/-- The external module action on the tensor product of the two complex vector spaces. -/
def externalModule : Module (A ⊗[ℂ] B) (M ⊗[ℂ] N) :=
  Module.compHom (M ⊗[ℂ] N)
    ((Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)).comp
      (Algebra.TensorProduct.map (Algebra.lsmul ℂ ℂ M : A →ₐ[ℂ] Module.End ℂ M)
        (Algebra.lsmul ℂ ℂ N : B →ₐ[ℂ] Module.End ℂ N))).toRingHom

/-- Every endomorphism for the algebra action is scalar multiplication. -/
def ScalarEnd (A M : Type*) [Ring A] [AddCommGroup M] [Module A M] [Module ℂ M] : Prop :=
  ∀ f : Module.End A M, ∃ c : ℂ, ∀ m : M, f m = c • m

theorem main : ∀ [IsSimpleModule A M] [IsSimpleModule B N],
    letI := externalModule (A := A) (B := B) (M := M) (N := N)
    IsSimpleModule (A ⊗[ℂ] B) (M ⊗[ℂ] N) ↔ ScalarEnd A M ∨ ScalarEnd B N := by
  sorry

end OMA.S_mo_138156
