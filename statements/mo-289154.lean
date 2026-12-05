import Mathlib
/-! # Recognizing locally convex spaces on which all bounded linear functionals are continuous
https://mathoverflow.net/questions/289154

A closed-graph criterion using arbitrary normed targets. Boundedness in the
source is von Neumann boundedness (absorption by every zero neighborhood).
-/
namespace OMA.S_mo_289154
open Bornology
variable {𝕜 : Type} [RCLike 𝕜]
def PreservesBounds {E F : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] (f : E →ₗ[𝕜] F) : Prop :=
  ∀ s : Set E, IsVonNBounded 𝕜 s → IsVonNBounded 𝕜 (f '' s)
theorem main :
    ∀ {𝕜 : Type} [RCLike 𝕜] (E : Type*) [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
    [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [T2Space E] [LocallyConvexSpace ℝ E],
    (∀ f : E →ₗ[𝕜] 𝕜, PreservesBounds f → Continuous f) ↔
    (∀ (F : Type) [NormedAddCommGroup F] [NormedSpace 𝕜 F] (f : E →ₗ[𝕜] F),
      PreservesBounds f → IsClosed {p : E × F | f p.1 = p.2}) := by sorry
end OMA.S_mo_289154
