import Mathlib
/-! # Ideals of a smooth ring
https://mathoverflow.net/questions/363110

The proposed reverse inclusion expressed by annihilation of the vanishing
ideal of the reduced level-set germ, in the ambient manifold tangent space.
-/
namespace OMA.S_mo_363110
open Filter Topology
open scoped Manifold ContDiff

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (K : Type) [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    (F : M → K) (p : M) (v : TangentSpace 𝓘(ℝ,E) p), ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,K) ∞ F → F p = 0 →
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,K) F p v = 0 → ∀ h : M → ℝ, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ h p →
    (∀ᶠ x in 𝓝 p, F x = 0 → h x = 0) → mfderiv 𝓘(ℝ,E) 𝓘(ℝ,K) F p v = 0 ∧ mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) h p v = 0 := by sorry
end OMA.S_mo_363110
