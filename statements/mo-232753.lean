import Mathlib

/-! Source: https://mathoverflow.net/questions/232753 -/

namespace OMA.S_mo_232753

/-- If the outer action preserves both factors of the inner semidirect
product, one can regroup the factors and keep the same underlying coordinates. -/
theorem main : ∀ (A N K : Type) [Group A] [Group N] [Group K]
    (α : N →* MulAut A) (θ : K →* MulAut (A ⋊[α] N))
    (β : K →* MulAut A) (γ : K →* MulAut N),
    (∀ (k : K) (a : A) (n : N), θ k ⟨a, n⟩ = ⟨β k a, γ k n⟩) →
    ∃ (δ : (N ⋊[γ] K) →* MulAut A)
      (e : ((A ⋊[α] N) ⋊[θ] K) ≃* (A ⋊[δ] (N ⋊[γ] K))),
      (∀ (n : N) (k : K) (a : A), δ ⟨n, k⟩ a = α n (β k a)) ∧
      (∀ (a : A) (n : N) (k : K), e ⟨⟨a, n⟩, k⟩ = ⟨a, ⟨n, k⟩⟩) := by sorry

end OMA.S_mo_232753
