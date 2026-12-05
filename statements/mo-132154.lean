import Mathlib

/-!
# Tensors as bilinear maps on the dual spaces

Source: https://mathoverflow.net/questions/132154
Credit: @marcusbuffett

The identification is characterized by evaluation on covectors. It
also turns applying a linear map to each tensor factor into
precomposition by the two dual maps, without choosing bases.
-/

open Module TensorProduct
open scoped TensorProduct

namespace OMA.S_mo_132154

noncomputable def evaluate {K V W : Type} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] :
    V ⊗[K] W →ₗ[K] (Dual K V →ₗ[K] Dual K W →ₗ[K] K) :=
  (TensorProduct.lcurry (RingHom.id K) (Dual K V) (Dual K W) K).comp
    ((TensorProduct.dualDistrib K (Dual K V) (Dual K W)).comp
      (TensorProduct.map (Module.Dual.eval K V) (Module.Dual.eval K W)))

theorem main :
    ∀ (K V W : Type) [Field K]
      [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      [AddCommGroup W] [Module K W] [FiniteDimensional K W],
      Function.Bijective (evaluate (K := K) (V := V) (W := W)) ∧
      (∀ (v : V) (w : W) (φ : Dual K V) (ψ : Dual K W),
        evaluate (v ⊗ₜ[K] w) φ ψ = φ v * ψ w) ∧
      ∀ (V' W' : Type) [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']
        (a : V →ₗ[K] V') (b : W →ₗ[K] W') (t : V ⊗[K] W)
        (φ : Dual K V') (ψ : Dual K W'),
        evaluate (TensorProduct.map a b t) φ ψ =
          evaluate t (φ.comp a) (ψ.comp b) := by
  sorry

end OMA.S_mo_132154
