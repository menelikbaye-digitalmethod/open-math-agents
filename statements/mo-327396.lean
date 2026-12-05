import Mathlib

/-! # Scaling Yetter--Drinfeld Modules
Source: https://mathoverflow.net/questions/327396

Counterexample over the fixed unit Hopf algebra H = ℂ on V = ℂ. The standard scalar action and coaction v ↦ 1 ⊗ v give the flip. Here the counit is the identity of ℂ, so the counit law uses the left unitor. We even allow arbitrary bilinear actions and linear coactions satisfying only the unit and counit laws. The last equality asks that their Sweedler braiding formula give the scaled flip on pure tensors.
-/
namespace OMA.S_mo_327396
open scoped TensorProduct

theorem main : ∀ c : ℂ, c ≠ 1 → ¬ ∃ (act : ℂ →ₗ[ℂ] ℂ →ₗ[ℂ] ℂ) (δ : ℂ →ₗ[ℂ] TensorProduct ℂ ℂ ℂ),
    (∀ w, act 1 w = w) ∧ (∀ v, TensorProduct.lid ℂ ℂ (δ v) = v) ∧
    ∀ v w, TensorProduct.map (act.flip w) (LinearMap.id : ℂ →ₗ[ℂ] ℂ) (δ v) = c • (w ⊗ₜ[ℂ] v) := by sorry
end OMA.S_mo_327396
