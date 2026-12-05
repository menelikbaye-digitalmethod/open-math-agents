import OMAStatements.S_mo_484029
import Mathlib

open OMA.S_mo_484029

private theorem finite_induced {G : Type*} [Group G] (q : FiniteTarget G) :
    @IsTopologicalGroup G (TopologicalSpace.induced q.hom (⊥ : TopologicalSpace q.H)) inferInstance := by
  letI : Group q.H := q.instGroup
  letI : TopologicalSpace q.H := ⊥
  letI : DiscreteTopology q.H := ⟨rfl⟩
  letI : TopologicalSpace G := TopologicalSpace.induced q.hom (⊥ : TopologicalSpace q.H)
  exact Topology.IsInducing.topologicalGroup q.hom ⟨rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_484029.main := by
  refine ⟨?_, ?_⟩
  · intro X inst
    exact topologicalGroup_iInf finite_induced
  · intro G H g h f
    apply continuous_iInf_rng.mpr
    intro q
    apply continuous_induced_rng.mpr
    letI : Group q.H := q.instGroup
    let r : FiniteTarget G := ⟨q.H, q.instGroup, q.finite, q.hom.comp f⟩
    exact continuous_iInf_dom (i := r) continuous_induced_dom
