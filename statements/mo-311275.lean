import Mathlib

/-!
# Closed graph theorem

Source: https://mathoverflow.net/questions/311275

The closed graph theorem, which the question asks to derive directly from the uniform boundedness
principle: a linear map T : X → Y between Banach spaces (over ℝ or ℂ) whose graph is closed is
continuous. The statement formalized here is the theorem itself.
-/

namespace OMA.S_mo_311275

theorem main : ∀ (𝕜 : Type*) [RCLike 𝕜] (X Y : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y] (T : X →ₗ[𝕜] Y),
    IsClosed (T.graph : Set (X × Y)) → Continuous T := by
  sorry
end OMA.S_mo_311275
