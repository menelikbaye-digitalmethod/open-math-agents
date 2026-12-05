import Mathlib

/-!
# An isometric extension to the closure of a Hilbert space image

Source: https://mathoverflow.net/questions/124610
Credit: @marcusbuffett

For an injective continuous linear map (f), a metric on the closure of
the image can induce the inherited topology and make (f) an isometry
exactly when (f) is a topological embedding with closed image.
In that case the entire Hilbert structure can be transported along (f)
to the closure, giving it the desired Fréchet topology.
-/

open Set Topology

namespace OMA.S_mo_124610

theorem main :
    ∀ (𝕜 : Type) [RCLike 𝕜] (H X : Type)
      [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
      [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
      [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X]
      (f : H →L[𝕜] X) (_ : Function.Injective f),
      let F := ↥(closure (range f))
      let g : H → F := fun x => ⟨f x, subset_closure ⟨x, rfl⟩⟩
      (∃ d : MetricSpace F,
        letI := d
        d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = TopologicalSpace.induced Subtype.val
          (inferInstance : TopologicalSpace X) ∧ Isometry g) ↔
        IsEmbedding f ∧ IsClosed (range f) := by
  sorry

end OMA.S_mo_124610
