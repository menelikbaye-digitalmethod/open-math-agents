import Mathlib
/-! # Criteria for the completion of an ultrabornological locally convex vector space to remain (ultra)bornological
https://mathoverflow.net/questions/505943 -/
namespace OMA.S_mo_505943
open Set Filter Topology Bornology
variable (K : Type) [RCLike K]
/-- Banach-source final locally convex topology, tested by linear maps into Banach spaces. -/
def Ultra (X : Type) [AddCommGroup X] [Module K X] [TopologicalSpace X] : Prop :=
  ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace K F] [CompleteSpace F] (f : X →ₗ[K] F),
    (∀ (B : Type) [NormedAddCommGroup B] [NormedSpace K B] [CompleteSpace B] (g : B →L[K] X), Continuous (f.comp g.toLinearMap)) → Continuous f
theorem main : ∀ (K : Type) [RCLike K] (E : Type) [AddCommGroup E] [Module K E]
    [UniformSpace E] [IsUniformAddGroup E] [T2Space E] [CompleteSpace E] [ContinuousSMul K E]
    [Module ℝ E] [IsScalarTower ℝ K E] [LocallyConvexSpace ℝ E] (D : Submodule K E), D ≠ ⊤ → Dense (D : Set E) →
    (¬ ∃ V ∈ 𝓝 (0 : D), IsVonNBounded K V) → Ultra K D →
    (∀ x : E, ∃ (B : Type) (_ : NormedAddCommGroup B) (_ : NormedSpace K B) (_ : CompleteSpace B)
      (g : B →L[K] E) (b : B), g b = x ∧ b ∈ closure (g ⁻¹' (D : Set E))) → Ultra K E := by sorry
end OMA.S_mo_505943
