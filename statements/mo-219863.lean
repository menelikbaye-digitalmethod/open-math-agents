import Mathlib

namespace OMA.S_mo_219863

open Filter Topology
open scoped UniformConvergence

/-- For real or complex scalars, the full uniform function space is complete, but
on an infinite set its pointwise multiplication and scalar action are discontinuous.

A unital topological algebra admits a closed algebra embedding into that space
exactly when it is Hausdorff and complete and has a family of scalar characters
indexed by the given set whose common closed unit disk is a bounded neighborhood of zero.
Completeness here uses the additive group uniformity. -/
theorem main :
    ∀ (K Ω : Type*) [RCLike K],
      CompleteSpace (Ω →ᵤ K) ∧
      (Infinite Ω → ¬ ContinuousSMul K (Ω →ᵤ K) ∧ ¬ ContinuousMul (Ω →ᵤ K)) ∧
      ∀ (A : Type*) [Ring A] [Algebra K A] [UniformSpace A] [IsUniformAddGroup A]
        [IsTopologicalRing A] [ContinuousSMul K A],
        (∃ F : A →ₐ[K] (Ω → K), IsClosedEmbedding (fun a ↦ UniformFun.ofFun (F a))) ↔
        T2Space A ∧ CompleteSpace A ∧ ∃ χ : Ω → (A →ₐ[K] K),
          {a : A | ∀ ω, ‖χ ω a‖ ≤ 1} ∈ 𝓝 0 ∧
          Bornology.IsVonNBounded K {a : A | ∀ ω, ‖χ ω a‖ ≤ 1} := by sorry

end OMA.S_mo_219863
