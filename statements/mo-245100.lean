import Mathlib
/-! # The uses of the polar topology in topological vector spaces
https://mathoverflow.net/questions/245100

The bounded-set polar topology on the continuous dual of a real or complex
normed space is the operator-norm topology. We express the equality by
characterizing convergence along every filter. -/
namespace OMA.S_mo_245100
open Filter Topology
theorem main : ∀ {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  (l : Filter ι) (f : ι → E →L[𝕜] 𝕜) (g : E →L[𝕜] 𝕜),
  Tendsto f l (𝓝 g) ↔ ∀ B : Set E, (∃ R : ℝ, ∀ x ∈ B, ‖x‖ ≤ R) → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ x ∈ B, ‖f i x - g x‖ < ε := by sorry
end OMA.S_mo_245100
