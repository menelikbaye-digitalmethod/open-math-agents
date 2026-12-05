import Mathlib
/-! # Quasinilpotent vectors of Newton potential vanish
https://mathoverflow.net/questions/326392

Spectral formulation, applicable to the given Newton operator on L².
-/
namespace OMA.S_mo_326392
open Filter Topology
theorem main : ∀ {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (T : E →L[𝕜] E) (b : HilbertBasis ι 𝕜 E) (eig : ι → 𝕜),
    (∀ x y, inner 𝕜 (T x) y = inner 𝕜 x (T y)) →
    (∀ i, T (b i) = eig i • b i) → (∀ i, eig i ≠ 0) →
    ∀ q : E, Tendsto (fun n : ℕ => ‖(T ^ n) q‖ ^ (1 / (n : ℝ))) atTop (𝓝 0) → q = 0 := by sorry
end OMA.S_mo_326392
