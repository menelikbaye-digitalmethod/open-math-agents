import Mathlib
/-! # Given a Serre fibration between manifolds, how ugly can it be?
https://mathoverflow.net/questions/116231 -/
namespace OMA.S_mo_116231
open Set
open scoped Manifold ContDiff
variable {E F M N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
/-- The path lifting clause of the smooth Serre property (the parameter cube is a point). -/
def LiftsPaths (f : M → N) : Prop := ∀ (x : M) (p : ℝ → N), ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,F) ∞ p (Icc 0 1) → p 0 = f x → ∃ l : ℝ → M, ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ l (Icc 0 1) ∧ l 0 = x ∧ EqOn (f ∘ l) p (Icc 0 1)
theorem main : ∀ (f : M → N), ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f → LiftsPaths (E := E) (F := F) f → ∀ x, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x) := by sorry
end OMA.S_mo_116231
