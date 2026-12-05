import Mathlib

/-!
# The convex pigeonhole principle in Banach spaces

Source: https://mathoverflow.net/questions/403406
Credit: @marcusbuffett

This states the universal validity of CAPH, answering the author's Question 2
in the negative. Convex combinations use real scalars, including when the
closed linear subspaces are complex. The interior in the conclusion uses the
subspace topology on Y.
-/
namespace OMA.S_mo_403406

def thick {E : Type*} [NormedAddCommGroup E] (A : Set E) (ε : ℝ) : Set E :=
  {x | ‖x‖ = 1 ∧ ∃ a ∈ A, dist x a < ε}

theorem main : ∀ (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E],
    ¬ FiniteDimensional 𝕜 E → ∀ A : Set E, (∀ x ∈ A, ‖x‖ = 1) →
    (∀ Y : Submodule 𝕜 E, IsClosed (Y : Set E) → ¬ FiniteDimensional 𝕜 Y →
      ∃ x ∈ A, x ∈ Y) →
    ∀ ε : ℝ, 0 < ε → ∃ Y : Submodule 𝕜 E, IsClosed (Y : Set E) ∧
      ¬ FiniteDimensional 𝕜 Y ∧
      (interior ((fun y : Y => (y : E)) ⁻¹' closedConvexHull ℝ (thick A ε))).Nonempty := by sorry

end OMA.S_mo_403406
