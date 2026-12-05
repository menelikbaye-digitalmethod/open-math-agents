import OMAStatements.S_mo_107785
import Mathlib
open OMA.S_mo_107785 Topology
theorem OMA.solution : type_of% @OMA.S_mo_107785.main := by
  intro ι X t _h
  constructor
  · rintro ⟨⟨m, hm⟩⟩
    refine ⟨fun i => ⟨MetricSpace.induced (Sigma.mk i) sigma_mk_injective m, ?_⟩⟩
    change TopologicalSpace.induced (Sigma.mk i) m.toUniformSpace.toTopologicalSpace = t i
    rw [hm]
    exact (IsOpenEmbedding.sigmaMk.isInducing.eq_induced).symm
  · rintro ⟨f⟩
    letI ms : ∀ i, MetricSpace (X i) := fun i => (f i).val.replaceTopology (f i).property.symm
    refine ⟨⟨Metric.Sigma.metricSpace, ?_⟩⟩
    rfl
