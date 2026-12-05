import Mathlib

namespace OMA.S_mo_331156

/-- Does every holomorphic automorphism of complex affine space admit a
holomorphic automorphism as a compositional square root?
Source: https://mathoverflow.net/questions/331156 -/
theorem main :
    ∀ (n : ℕ) (F : (Fin n → ℂ) ≃ (Fin n → ℂ)),
      Differentiable ℂ F → Differentiable ℂ F.symm →
      ∃ G : (Fin n → ℂ) ≃ (Fin n → ℂ),
        Differentiable ℂ G ∧ Differentiable ℂ G.symm ∧
          (G : (Fin n → ℂ) → (Fin n → ℂ)) ∘ G = F := by
  sorry

end OMA.S_mo_331156
