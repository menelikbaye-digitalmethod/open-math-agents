import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# An automorphism of a tensor product commuting with the right-factor automorphisms

Source: https://mathoverflow.net/questions/268589
Credit: @marcusbuffett

Automorphisms are complex-linear, and tensor products are algebraic.
-/

namespace OMA.S_mo_268589

open scoped TensorProduct

universe u v

theorem main : ∀ (V : Type u) (W : Type v) [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (f : V ⊗[ℂ] W ≃ₗ[ℂ] V ⊗[ℂ] W),
    (∀ (g : W ≃ₗ[ℂ] W) (z : V ⊗[ℂ] W),
      f (TensorProduct.congr (LinearEquiv.refl ℂ V) g z) =
        TensorProduct.congr (LinearEquiv.refl ℂ V) g (f z)) →
    ∃ h : V ≃ₗ[ℂ] V, f = TensorProduct.congr h (LinearEquiv.refl ℂ W) := by
  sorry

end OMA.S_mo_268589
