import Mathlib
/-! # Analog of Haar element in an algebra
https://mathoverflow.net/questions/280548
-/
namespace OMA.S_mo_280548
open TensorProduct
/-- Multiply the two tensor factors in their indicated order after forgetting the opposite. -/
noncomputable def mult (k A : Type) [Field k] [Ring A] [Algebra k A] : Aᵐᵒᵖ ⊗[k] A →ₗ[k] A := TensorProduct.lift ((LinearMap.mul k A).comp (MulOpposite.opLinearEquiv k).symm.toLinearMap)
/-- A universal enveloping-algebra projector, including the three requested identities. A bimodule is represented by a module over the enveloping algebra. -/
theorem main : ∀ (k A : Type) [Field k] [Ring A] [Algebra k A], ∃ T : Aᵐᵒᵖ ⊗[k] A, (∀ a : A, T * (MulOpposite.op a ⊗ₜ[k] 1) = (1 ⊗ₜ[k] a) * T) ∧ mult k A T = 1 ∧ T*T=T ∧ ∀ (M : Type) [AddCommGroup M] [Module (Aᵐᵒᵖ ⊗[k] A) M], (∀ x : M, ∀ a : A, (MulOpposite.op a ⊗ₜ[k] (1:A)) • (T • x) = ((1:Aᵐᵒᵖ) ⊗ₜ[k] a) • (T • x)) ∧ (∀ x : M, (∀ a : A, (MulOpposite.op a ⊗ₜ[k] (1:A)) • x = ((1:Aᵐᵒᵖ) ⊗ₜ[k] a) • x) → T • x = x) := by sorry
end OMA.S_mo_280548
