import Mathlib
/-! # Geometric interpretation of splitting of sequence associated to a homogeneous space
https://mathoverflow.net/questions/242374

At the identity of the orbit submersion, a splitting is a horizontal lift: its image is a transverse plane, and it picks the unique velocity in that plane projecting to the prescribed velocity at p. Every transverse plane occurs, without isotropy equivariance.
-/
namespace OMA.S_mo_242374
open scoped ContDiff Manifold
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {H K : Type*} [TopologicalSpace H] [TopologicalSpace K] (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)
variable {G M : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G] [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [MulAction G M] [MulAction.IsPretransitive G M]
theorem main : ∀ (p : M), ContMDiff (I.prod J) J ∞ (fun q : G × M => q.1 • q.2) →
  let d := (mfderiv I J (fun g : G => g • p) (1 : G)).toLinearMap
  Function.Surjective d → ∀ P : Submodule ℝ (TangentSpace I (1 : G)),
    IsCompl d.ker P ↔ ∃! s : TangentSpace J ((1 : G) • p) →ₗ[ℝ] TangentSpace I (1 : G), d.comp s = LinearMap.id ∧ s.range = P := by sorry
end OMA.S_mo_242374
