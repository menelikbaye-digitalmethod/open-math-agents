import Mathlib

/-!
# Continuous duals of dense subspaces and dense subsets
Source: https://mathoverflow.net/questions/394504

Restriction gives a bijection of continuous duals for a dense linear subspace.
For a dense subset without a linear structure, use the continuous dual of its
linear span. Values on the subset determine the functional on the span, and
every such functional is the restriction of an ambient continuous functional.
-/

open Topology

namespace OMA.S_mo_394504

theorem main :
    ∀ (X : Type*) [AddCommGroup X] [UniformSpace X] [IsUniformAddGroup X]
      [Module ℝ X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
      [CompleteSpace X] [TopologicalSpace.SeparableSpace X],
      (∀ D : Submodule ℝ X, Dense (D : Set X) →
        Function.Bijective (fun f : X →L[ℝ] ℝ => f.comp D.subtypeL)) ∧
      (∀ D : Set X, Dense D →
        let S := Submodule.span ℝ D
        let value (f : S →L[ℝ] ℝ) (x : D) := f ⟨x, Submodule.subset_span x.property⟩
        Function.Injective value ∧
        Set.range value = Set.range (fun f : X →L[ℝ] ℝ => fun x : D => f x)) := by
  sorry

end OMA.S_mo_394504
