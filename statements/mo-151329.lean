import Mathlib
/-! # Laplacians associated to symplectic cohomologies
https://mathoverflow.net/questions/151329

Work on the smooth-form domains with their real L² inner products. A denotes
incoming ddΛ, B and C the outgoing d and dΛ; the primed maps are formal adjoints.
-/
namespace OMA.S_mo_151329
open scoped InnerProductSpace
theorem main : ∀ {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (A A' : E →ₗ[ℝ] E) (B : E →ₗ[ℝ] F) (B' : F →ₗ[ℝ] E)
    (C : E →ₗ[ℝ] G) (C' : G →ₗ[ℝ] E),
    (∀ u v, ⟪A u, v⟫_ℝ = ⟪u, A' v⟫_ℝ) →
    (∀ u v, ⟪B' u, v⟫_ℝ = ⟪u, B v⟫_ℝ) →
    (∀ u v, ⟪C' u, v⟫_ℝ = ⟪u, C v⟫_ℝ) →
    ∀ (w : ℝ), 0 < w → ∀ x : E,
    let L := A (A' x) + w • (B' (B x) + C' (C x))
    ⟪L, x⟫_ℝ = ‖A' x‖ ^ 2 + w * (‖B x‖ ^ 2 + ‖C x‖ ^ 2) ∧
    (L = 0 ↔ A' x = 0 ∧ B x = 0 ∧ C x = 0) := by sorry
end OMA.S_mo_151329
