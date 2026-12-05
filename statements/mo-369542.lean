import Mathlib
/-! # Tor and inverse images
https://mathoverflow.net/questions/369542

Affine-local free-resolution formulation. On Spec A × Spec B the second
pullback is A ⊗ N. For a free resolution P of the first module, extending P
to the product and then tensoring with the second pullback gives the complex
with terms (A ⊗ N) ⊗[A] Pᵢ by cancellation of extension of scalars.
We assert exactness in every positive degree (in fact for any exact pair).
-/
namespace OMA.S_mo_369542
open scoped TensorProduct
open TensorProduct

theorem main : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    (N : Type) [AddCommGroup N] [Module B N] [Module ℂ N] [IsScalarTower ℂ B N]
    (P Q T : Type) [AddCommGroup P] [AddCommGroup Q] [AddCommGroup T]
    [Module A P] [Module A Q] [Module A T] (d : P →ₗ[A] Q) (e : Q →ₗ[A] T),
    Function.Exact d e → Function.Exact (d.lTensor (A ⊗[ℂ] N)) (e.lTensor (A ⊗[ℂ] N)) := by sorry
end OMA.S_mo_369542
