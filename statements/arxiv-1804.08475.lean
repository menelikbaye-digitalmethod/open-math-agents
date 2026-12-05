import Mathlib.Algebra.Group.End
import Mathlib.Tactic.Group

namespace OMA.S_arxiv_1804_08475

/-- Lemma 3.12 of Borovoi, arXiv:1804.08475, on the underlying group actions.
A correction of the lifted inner twist is an action exactly when its
multiplicative defect cancels the image of the central cocycle. -/
theorem main :
    ∀ {Γ G Y : Type*} [Group Γ] [Group G]
    (σ : Γ →* MulAut G) (μ : Γ →* Equiv.Perm Y) (l : G →* Equiv.Perm Y)
    (hcompat : ∀ s g, μ s * l g = l (σ s g) * μ s)
    (c : Γ → G) (a : Γ → Equiv.Perm Y)
    (hcomm : ∀ s g, Commute (a s) (l g)),
    (∃ μ₀ : Γ →* Equiv.Perm Y, ∀ s, μ₀ s = a s * l (c s) * μ s) ↔
      ∀ s t, a s * (μ s * a t * (μ s)⁻¹) *
        l (c s * σ s (c t) * (c (s * t))⁻¹) * (a (s * t))⁻¹ = 1 := by sorry

end OMA.S_arxiv_1804_08475
