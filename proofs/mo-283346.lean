import OMAStatements.S_mo_283346

open TopologicalSpace
open scoped Topology

universe u

namespace OMA.P_mo_283346

open OMA.S_mo_283346

private structure MetricTest (X : Type u) (t : TopologicalSpace X) where
  Target : Type u
  metric : MetricSpace Target
  map : @ContinuousMap X Target t metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

private abbrev MetricTest.inducedTopology {X : Type u} {t : TopologicalSpace X}
    (q : MetricTest X t) : TopologicalSpace (@Closeds X t) :=
  let _ : TopologicalSpace X := t
  let _ : MetricSpace q.Target := q.metric
  induced (closureImage q.map) (@Closeds.uniformSpace q.Target inferInstance).toTopologicalSpace

-- The tests only use the given topology on X. Their targets carry Hausdorff uniformities.
private noncomputable abbrev hyperspace (X : Type u) (t : TopologicalSpace X) :
    TopologicalSpace (@Closeds X t) :=
  ⨅ q : MetricTest X t, q.inducedTopology

private theorem closureImage_comp {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) :
    closureImage (g.comp f) = closureImage g ∘ closureImage f := by
  funext s
  apply SetLike.coe_injective
  change closure (((g : Y → Z) ∘ (f : X → Y)) '' (s : Set X)) =
    closure (g '' closure (f '' (s : Set X)))
  rw [closure_image_closure g.continuous, Set.image_image]
  rfl

private theorem closureImage_id (X : Type u) [TopologicalSpace X] :
    closureImage (id : X → X) = id := by
  funext s
  apply SetLike.coe_injective
  change closure (id '' (s : Set X)) = (s : Set X)
  rw [Set.image_id, s.isClosed.closure_eq]

end OMA.P_mo_283346

open OMA.S_mo_283346 OMA.P_mo_283346 in
theorem OMA.solution : type_of% @OMA.S_mo_283346.main := by
  refine ⟨hyperspace, ?_, ?_⟩
  · intro X Y tX tY f
    apply continuous_iInf_rng.mpr
    intro q
    let _ : MetricSpace q.Target := q.metric
    apply continuous_induced_rng.mpr
    rw [← closureImage_comp f q.map]
    apply continuous_iff_le_induced.mpr
    let r : MetricTest X tX := ⟨q.Target, q.metric, q.map.comp f⟩
    exact iInf_le (fun q : MetricTest X tX => q.inducedTopology) r
  · intro X m c
    apply le_antisymm
    · let q : MetricTest X inferInstance := ⟨X, m, ContinuousMap.id X⟩
      have h := iInf_le (fun q : MetricTest X inferInstance => q.inducedTopology) q
      change hyperspace X inferInstance ≤
        induced (closureImage (id : X → X)) (@Closeds.uniformSpace X inferInstance).toTopologicalSpace at h
      simpa only [closureImage_id, induced_id] using h
    · apply le_iInf
      intro q
      let _ : MetricSpace q.Target := q.metric
      apply continuous_iff_le_induced.mp
      have h : UniformContinuous (q.map : X → q.Target) :=
        CompactSpace.uniformContinuous_of_continuous q.map.continuous
      let _ : UniformSpace (Set X) := UniformSpace.hausdorff X
      let _ : UniformSpace (Set q.Target) := UniformSpace.hausdorff q.Target
      have h' : UniformContinuous (closureImage q.map) :=
        Closeds.uniformContinuous_closure.comp (h.image_hausdorff.comp Closeds.uniformContinuous_coe)
      exact h'.continuous
