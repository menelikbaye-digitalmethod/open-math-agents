import Mathlib
/-! # Integrability of projected distributions in principal bundles
https://mathoverflow.net/questions/487256

A sufficient condition is fiberwise projectability together with trivial intersection
with the vertical tangent spaces. The argument applies to any smooth surjection,
in particular to a principal bundle projection. Integrability is expressed by
local immersed integral parametrizations of fixed positive dimension through every point.
-/
namespace OMA.S_mo_487256
open Set
open scoped Manifold ContDiff Topology
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {H J : Type*} [TopologicalSpace H] [TopologicalSpace J]
variable {I : ModelWithCorners ℝ E H} {L : ModelWithCorners ℝ F J}
variable {P K : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P] [TopologicalSpace K] [ChartedSpace J K] [IsManifold L ∞ K]
abbrev Param (r : ℕ) := Fin r → ℝ
def Integral (r : ℕ) (D : ∀ p : P, Submodule ℝ (TangentSpace I p)) : Prop :=
  ∀ p, ∃ (u : Set (Param r)) (f : Param r → P), IsOpen u ∧ 0 ∈ u ∧ f 0 = p ∧
    ContMDiffOn 𝓘(ℝ, Param r) I ∞ f u ∧ ∀ t ∈ u,
      Function.Injective (mfderiv 𝓘(ℝ, Param r) I f t) ∧
      LinearMap.range (mfderiv 𝓘(ℝ, Param r) I f t).toLinearMap = D (f t)
theorem main : ∀ (π : P → K) (r : ℕ) (D : ∀ p : P, Submodule ℝ (TangentSpace I p))
    (B : ∀ k : K, Submodule ℝ (TangentSpace L k)), 0 < r → Function.Surjective π → ContMDiff I L ∞ π →
    Integral r D → (∀ p, (D p).map (mfderiv I L π p).toLinearMap = B (π p)) →
    (∀ p, Set.InjOn (mfderiv I L π p) (D p)) → Integral r B := by sorry
end OMA.S_mo_487256
