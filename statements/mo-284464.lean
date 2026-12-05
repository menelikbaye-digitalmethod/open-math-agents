import Mathlib

/-!
# Tensor product and direct product

Source: https://mathoverflow.net/questions/284464

For a fixed module and index type, testing injectivity of the tensor-to-product map on every
constant family is equivalent to testing it on every family. This also answers whether
flatness is needed for the implication in the posted answer.
-/

namespace OMA.S_mo_284464

open scoped TensorProduct

noncomputable def comparison {R M I : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (N : I → Type) [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] :
    M ⊗[R] (∀ i, N i) →ₗ[R] (∀ i, M ⊗[R] N i) :=
  LinearMap.pi fun i => TensorProduct.map LinearMap.id (LinearMap.proj i)

theorem main : ∀ (R M I : Type) [CommRing R] [AddCommGroup M] [Module R M],
    (∀ (P : Type) [AddCommGroup P] [Module R P],
      Function.Injective (comparison (R := R) (M := M) (fun _ : I => P))) ↔
    (∀ (N : I → Type) [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)],
      Function.Injective (comparison (R := R) (M := M) N)) := by
  sorry

end OMA.S_mo_284464
