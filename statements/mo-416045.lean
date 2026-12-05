import Mathlib
/-! # A question about Voiculescu's theorem
https://mathoverflow.net/questions/416045

Unital absorption formulation, with no separability assumption on the Hilbert spaces.
Here `diag` is the direct-sum representation on the Hilbert direct sum. -/
namespace OMA.S_mo_416045
noncomputable def diag {H K : Type} [NormedAddCommGroup H] [NormedAddCommGroup K] [NormedSpace ℂ H] [NormedSpace ℂ K] (a : H →L[ℂ] H) (b : K →L[ℂ] K) : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K) :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ H K
  e.symm.toContinuousLinearMap.comp ((a.prodMap b).comp e.toContinuousLinearMap)
theorem main : ∀ (A H K : Type) [CStarAlgebra A] [TopologicalSpace.SeparableSpace A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K)), (∀ a, IsCompactOperator (π a) → a = 0) → ∃ U : ℕ → H ≃ₗᵢ[ℂ] WithLp 2 (H × K), ∀ a, let d := fun n => ((U n).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp ((diag (π a) (ρ a)).comp (U n).toContinuousLinearEquiv.toContinuousLinearMap)) - π a
    (∀ n, IsCompactOperator (d n)) ∧ Filter.Tendsto (fun n => ‖d n‖) Filter.atTop (nhds 0) := by sorry
end OMA.S_mo_416045
