import Mathlib

/-!
# MathOverflow 126897: A question about connected subsets of metric spaces

Source: https://mathoverflow.net/questions/126897
Credit: @YevhenDiachenko0

For a metric space `M` let `T(M)` be its topology and `C(M)` the collection of its connected
subsets. The post asks whether the class of metric spaces whose topology is determined by their
connected subsets could include all complete, connected and locally connected metric spaces.

Formalization: if two metrics `d`, `d'` on the same set `X` both make `X` a complete, connected and
locally connected metric space and have the same connected subsets, then they induce the same
topology; that is, on this class the topology is a function of the collection of connected subsets.
Conventions: connected subset = Mathlib `IsConnected` (nonempty and preconnected; nonemptiness does
not depend on the topology, so including the empty set changes nothing); completeness is
`CompleteSpace` for the uniformity of the metric. The post's collection `S` can be read as a class
on which `C(M)` determines `T(M)`, or as the class of those `M` whose topology is the only metric
topology with the connected sets `C(M)`. In either reading, if `S` contained every complete,
connected, locally connected metric space, this statement would hold, so it is the claim to settle.
-/

namespace OMA.S_mo_126897

theorem main : ∀ (X : Type) (d d' : MetricSpace X),
    @CompleteSpace X d.toPseudoMetricSpace.toUniformSpace →
    @ConnectedSpace X d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace →
    @LocallyConnectedSpace X d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace →
    @CompleteSpace X d'.toPseudoMetricSpace.toUniformSpace →
    @ConnectedSpace X d'.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace →
    @LocallyConnectedSpace X d'.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace →
    (∀ s : Set X,
      @IsConnected X d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace s ↔
      @IsConnected X d'.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace s) →
    d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      d'.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
  sorry

end OMA.S_mo_126897
