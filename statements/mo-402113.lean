import Mathlib
/-! # Corner compatibility for regular Neumann solutions
https://mathoverflow.net/questions/402113

A local necessary condition, independent of the interior source. On face i take a curve cᵢ ending at the edge at parameter zero (t ≤ 0), with terminal velocity the outward normal of the other face. Such directions are tangential at a right angle. Nᵢ is the normal along the curve, and Gᵢ the prescribed flux pulled back to it. The identity includes the normal-variation terms for curved faces. -/
namespace OMA.S_mo_402113
open Set

theorem main : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (p : E) (c₁ c₂ N₁ N₂ : ℝ → E) (G₁ G₂ : ℝ → ℝ) (a₁ a₂ : E),
    ContDiffAt ℝ 2 f p → c₁ 0 = p → c₂ 0 = p →
    HasDerivWithinAt c₁ (N₂ 0) (Iic 0) 0 → HasDerivWithinAt c₂ (N₁ 0) (Iic 0) 0 →
    HasDerivWithinAt N₁ a₁ (Iic 0) 0 → HasDerivWithinAt N₂ a₂ (Iic 0) 0 →
    (∀ t ∈ Iic 0, G₁ t = fderiv ℝ f (c₁ t) (N₁ t)) →
    (∀ t ∈ Iic 0, G₂ t = fderiv ℝ f (c₂ t) (N₂ t)) →
    derivWithin G₁ (Iic 0) 0 - fderiv ℝ f p a₁ = derivWithin G₂ (Iic 0) 0 - fderiv ℝ f p a₂ := by sorry
end OMA.S_mo_402113
