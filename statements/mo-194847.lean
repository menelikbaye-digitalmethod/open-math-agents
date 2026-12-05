import Mathlib

/-! Source: https://mathoverflow.net/questions/194847 -/

namespace OMA.S_mo_194847

def IsETF {𝕜 E ι : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [Fintype ι] (c A : ℝ) (v : ι → E) : Prop :=
  (∀ i, ‖v i‖ = 1) ∧
  (∀ i j, i ≠ j → ‖inner 𝕜 (v i) (v j)‖ = c) ∧
  (∀ x : E, ∑ i, ‖inner 𝕜 (v i) x‖ ^ 2 = A * ‖x‖ ^ 2)

/-- The phase of each individual off-diagonal inner product can be
prescribed freely on the circle of the given magnitude by rephasing a
single frame vector. Over the reals this permits either sign. -/
theorem main : ∀ (𝕜 E ι : Type) [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] (c A : ℝ) (v : ι → E),
    IsETF (𝕜 := 𝕜) c A v → 0 < c →
    ∀ i j : ι, i ≠ j → ∀ z : 𝕜, ‖z‖ = c →
      ∃ u : ι → 𝕜, (∀ k, ‖u k‖ = 1) ∧ (∀ k, k ≠ j → u k = 1) ∧
        IsETF (𝕜 := 𝕜) c A (fun k => u k • v k) ∧
        inner 𝕜 (u i • v i) (u j • v j) = z := by sorry

end OMA.S_mo_194847
