import Mathlib

/-! Source: https://mathoverflow.net/questions/302691 -/

namespace OMA.S_mo_302691

/-- Starting from a nontrivial positive determinant on a group of invertibles,
one can construct a multiplicative complex determinant attaining a negative value. -/
theorem main : ∀ (G : Type) [Group G] (δ : G →* ℝ),
    (∀ g, 0 < δ g) → (∃ g, δ g ≠ 1) →
    ∃ D : G →* ℂ, ∃ g, D g = -1 := by sorry

end OMA.S_mo_302691
