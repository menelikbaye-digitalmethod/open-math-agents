import OMAStatements.S_mo_272554
import Mathlib

private theorem constant_on_connected {X D : Type*} [TopologicalSpace X] [ConnectedSpace X]
    [TopologicalSpace D] [DiscreteTopology D] (f : C(X,D)) (x y : X) : f x = f y := by
  apply (isConnected_univ.image f f.continuous.continuousOn).isPreconnected.subsingleton
  · exact ⟨x, Set.mem_univ _, rfl⟩
  · exact ⟨y, Set.mem_univ _, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_272554.main := by
  intro X D _ _ _ _ x
  have h (f : C(X,D)) : f = ContinuousMap.const X (f x) := by
    ext y
    exact constant_on_connected f y x
  refine ⟨h, ?_, fun d => ⟨ContinuousMap.const X d, rfl⟩⟩
  intro f g
  constructor
  · rintro ⟨H⟩
    let p : C(unitInterval,D) := ⟨fun t => H (t,x), H.continuous.comp (continuous_id.prodMk continuous_const)⟩
    simpa [p] using constant_on_connected p 0 1
  · intro e
    have eq : f = g := (h f).trans ((congrArg (ContinuousMap.const X) e).trans (h g).symm)
    subst g
    exact ContinuousMap.Homotopic.refl f
